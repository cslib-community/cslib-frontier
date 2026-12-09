/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.TypeStar

/-!
# Christol's Automatic Algebraicity Theorem, Cartier Operators, and Furstenberg Closure

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of formal power
series over finite fields and commutative rings, P. Cartier's (1958) section operators, the four-way
equivalence of G. Christol (1979) and G. Christol, T. Kamae, M. Mendès France, and G. Rauzy (1980)
between algebraic power series, Ore `q`-linearized relations, finite `q`-kernels, and
least-significant-digit `q`-automatic sequences, H. Furstenberg's (1967) Hadamard-product closure
(corollary of Theorem 2, proved here via Christol's automaton product), arbitrary-field algebraic
ring closure, rationality via eventual periodicity, and classical automatic versus transcendental
power series (Thue–Morse, W. Rudin and H. S. Shapiro (1959/1951), L. E. Baum and M. M. Sweet
(1976), the Fredholm series `∑ X^(2^k)` over `ZMod 2` versus `ZMod 3` and `ℚ` (where numerical
value transcendence over `ℚ` by A. J. Kempner (1916) and K. Mahler (1929), as well as P. Fatou
(1906), yields formal power series transcendence over `ℚ(X)`), doubly-exponential series, and the
characteristic-two squares series).

This module uses a lightweight computable one-field structure `FormalSeries R` rather than
Mathlib's `PowerSeries` (`MvPowerSeries Unit R := (Unit →₀ ℕ) → R`) in
`Mathlib.RingTheory.PowerSeries.Basic` and `Mathlib.RingTheory.PowerSeries.Order`, whose
`Finsupp`-indexed `CommRing`, `IsDomain`, `coeff`, `mk`, `X`, and `Polynomial.coeToPowerSeries`
operations live in a `noncomputable section`. Wrapping `ℕ → R` avoids pointwise-multiplication
collisions while keeping Cartier operators, automata, and all automatic-sequence generators
computable (only `polyToSeries` and `evalSeriesPoly` are `noncomputable` via Mathlib's
`Polynomial`).

In-repo siblings and leaf-dependency disposition:
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.CartierRootCircuit`
  (`Cslib.Circuits.Arithmetic.cartierCoeff`) handles multivariate `MvPolynomial` Cartier root
  extraction over perfect fields for low-characteristic PIT, and
  `CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial` treats
  characteristic-two linearized polynomials; this module complements them with univariate computable
  `q`-Cartier operators and general-`q` Ore relations on `FormalSeries`.
* `CslibFrontier.Foundations.FieldTheory.OreLinearizedStickelbergerAndRabin` develops
  general-`q` Ore linearized polynomials over finite fields together with determinant/resultant
  and Möbius-inversion machinery; our `IsOreAlgebraicSeries` is a lightweight `FormalSeries`-level
  predicate needing none of those polynomial/matrix/resultant imports.
* `CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov`
  defines `Cslib.Combinatorics.Words.IsEventuallyPeriodic` (matching `IsEventuallyPeriodicSeq`) and
  `Bool`-valued `Cslib.Combinatorics.Words.thueMorse` (paralleling `ZMod 2`-valued `tmBit`).
  Because this file is a lightweight pure-Mathlib `-- upstream: candidate` leaf with only `5`
  `public import`s and `0` in-repo library dependencies beyond `CslibFrontier.Init`, it retains
  these two self-contained local definitions rather than pulling in combinatorics-on-words or
  finite-field polynomial/determinant/resultant dependencies.

## Main definitions

* `Cslib.RingTheory.ChristolAutomaticSeries.FormalSeries`: Formal power series `ℕ → R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.instCommRingFormalSeries`: Cauchy-convolution
  commutative ring structure on `FormalSeries R`, with `@[simp]` coefficient equations
  `formalSeries_coeff_zero`, `formalSeries_coeff_one`, `formalSeries_coeff_add`,
  `formalSeries_coeff_neg`, `formalSeries_coeff_sub`, and `formalSeries_coeff_mul`.
* `Cslib.RingTheory.ChristolAutomaticSeries.instIsDomainFormalSeries`: Integral-domain instance on
  `FormalSeries R` whenever `R` is an integral domain.
* `Cslib.RingTheory.ChristolAutomaticSeries.seriesX`: The indeterminate `X` in `FormalSeries R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.polyToSeries`: Ring embedding `Polynomial R →+*
  FormalSeries R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.seriesDilate`: Exponent dilation `f(X^m)`.
* `Cslib.RingTheory.ChristolAutomaticSeries.cartierOp`: Cartier section operator `Λ_{q, r}`.
* `Cslib.RingTheory.ChristolAutomaticSeries.cartierIter`: Iterated Cartier operator `Λ_{q, k, r}`.
* `Cslib.RingTheory.ChristolAutomaticSeries.evalSeriesPoly`: Evaluation of `P ∈ R[X][Y]` at `f`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsAlgebraicSeries`: Algebraicity over `R[X]`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsOreAlgebraicSeries`: Nontrivial Ore `q`-linearized
  algebraic relation over `F[X]`.
* `Cslib.RingTheory.ChristolAutomaticSeries.seriesQKernel`: The `q`-kernel of `f`.
* `Cslib.RingTheory.ChristolAutomaticSeries.natDigitsLSD`: Least-significant-first base-`q` digits.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton`: Deterministic finite automaton
  with output (DFAO) reading base-`q` digits least-significant first with trailing-zero invariance.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalDigits`: DFAO output on digits.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalNat`: DFAO output on `n : ℕ`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsQAutomatic`: `q`-automaticity of a sequence.
* `Cslib.RingTheory.ChristolAutomaticSeries.hadamardMul`: Coefficientwise Hadamard product.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsRationalSeries`: Rationality over `R[X]`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsEventuallyPeriodicSeq`: Eventual periodicity.
* `Cslib.RingTheory.ChristolAutomaticSeries.tmBit`,
  `Cslib.RingTheory.ChristolAutomaticSeries.tmSeries`: Thue–Morse sequence and series.
* `Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroBit`,
  `Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroSeries`: Rudin–Shapiro sequence and series.
* `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetBit`,
  `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries`: Baum–Sweet sequence and series.
* `Cslib.RingTheory.ChristolAutomaticSeries.isPowTwo`,
  `Cslib.RingTheory.ChristolAutomaticSeries.fredholmSeries`: Power-of-two indicator and Fredholm
  series `∑ X^(2^k)`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isDoubleExpTwo`,
  `Cslib.RingTheory.ChristolAutomaticSeries.doubleExpSeries`: Doubly-exponential indicator and
  series `∑ X^(2^(2^k))`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isNatSquare`,
  `Cslib.RingTheory.ChristolAutomaticSeries.squaresSeries`: Perfect-square indicator and series
  `∑ X^(m^2)`.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.polyToSeries_spec`: Coefficient formula, `X`-mapping,
  and injectivity of `polyToSeries`.
* `Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_pow_card_pow_eq_dilate`: Iterated
  Frobenius `f ^ (q ^ k) = seriesDilate (q ^ k) f` over every finite field `F` of card `q`.
* `Cslib.RingTheory.ChristolAutomaticSeries.cartierOp_section_semilinear_and_iter`: One-step and
  `k`-step `q`-section decompositions, Frobenius semi-linearity, and LSD composition law.
* `Cslib.RingTheory.ChristolAutomaticSeries.natDigitsLSD_spec`: Recurrence and base-`q` evaluation
  identity for `natDigitsLSD`.
* `Cslib.RingTheory.ChristolAutomaticSeries.FiniteLSDAutomaton.evalDigits_append_zeros`:
  Trailing-zero padding invariance of `FiniteLSDAutomaton.evalDigits`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isOreAlgebraicSeries_exists_coeff_zero_ne_zero`:
  Inseparable-safe Ore normalization `c 0 ≠ 0` by Cartier section descent.
* `Cslib.RingTheory.ChristolAutomaticSeries.christol_four_way_algebraic_iff`: Christol–Kamae–
  Mendès France–Rauzy four-way equivalence over every finite field.
* `Cslib.RingTheory.ChristolAutomaticSeries.furstenberg_hadamard_and_pointwise_algebraic`:
  Furstenberg Hadamard-product and arbitrary binary pointwise-combiner closure.
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_cartierOp`: Unary Cartier section
  closure of finite-field algebraic power series.
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_ring_closure`: Ring closure of
  algebraic power series over any field `F`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isRationalSeries_iff_eventuallyPeriodic`: Rationality
  iff eventual periodicity over finite fields, plus rationality implies algebraicity.
* `Cslib.RingTheory.ChristolAutomaticSeries.tmSeries_algebraic_and_not_rational`: Recurrence,
  exact quadratic, 2-state DFAO, and irrationality for Thue–Morse.
* `Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroSeries_algebraic_and_not_rational`:
  Recurrence, exact quadratic, 4-state DFAO, and irrationality for Rudin–Shapiro.
* `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries_cubic_algebraic_and_not_quadratic`:
  Recurrence, exact irreducible cubic `B^3 + X B + 1 = 0`, Ore relation, 3-state DFAO,
  non-rationality, and non-quadraticity for Baum–Sweet.
* `Cslib.RingTheory.ChristolAutomaticSeries.fredholm_chasm_and_transcendental_gallery`: Indicator
  specifications, Fredholm algebraicity/non-rationality over `ZMod 2` versus transcendence over
  `ZMod 3` and `ℚ`, and transcendence of `doubleExpSeries` and `squaresSeries` over `ZMod 2`.

## References

* P. Cartier, *Questions de rationalité des diviseurs en géométrie algébrique*,
  *Bull. Soc. Math. France* **86** (1958), 177–251.
* G. Christol, *Ensembles presque périodiques $k$-reconnaissables*,
  *Theoret. Comput. Sci.* **9**(1) (1979), 141–145 (prime-field $\mathbb{F}_p$ case).
* G. Christol, T. Kamae, M. Mendès France, and G. Rauzy,
  *Suites algébriques, automates et substitutions*, *Bull. Soc. Math. France* **108** (1980),
  401–419 (general finite fields $\mathbb{F}_q$, $q$-kernels, and substitutions).
* H. Furstenberg, *Algebraic functions over finite fields*, *J. Algebra* **7**(2) (1967),
  271–277 (Theorem 2 proves the diagonal-of-rational-series theorem, with finite-field
  Hadamard-product closure as a corollary; proved here via Christol's automaton product).
* L. E. Baum and M. M. Sweet, *Continued fractions of algebraic power series in characteristic 2*,
  *Ann. of Math.* (2) **103**(3) (1976), 593–610 (cubic $f^3 + x^{-1} f + 1 = 0$ in
  $\mathbb{F}_2((x^{-1}))$ on p. 596, written here in $X = x^{-1}$ in $\mathbb{F}_2[[X]]$ as
  $B^3 + X B + 1 = 0$).
* H. S. Shapiro, *Extremal problems for polynomials and power series*, S.M. Thesis,
  Massachusetts Institute of Technology (1951).
* W. Rudin, *Some theorems on Fourier coefficients*, *Proc. Amer. Math. Soc.* **10**(6) (1959),
  855–859.
* G. Mittag-Leffler, *Sur une transcendante remarquable, découverte par M. Fredholm*,
  *C. R. Acad. Sci. Paris* **110** (1890), 627–629 (reprinted in *Acta Math.* **15** (1891),
  279–280 as *Sur une transcendante remarquable trouvée par M. Fredholm*; Fredholm's 1890 series
  was $\sum a^n z^{n^2}$, whereas $\sum X^{2^k}$ is called the Fredholm series in the
  automatic-sequences literature; formal power series transcendence of $\sum X^{2^k}$ over
  $\mathbb{Q}(X)$ follows from P. Fatou, *Séries trigonométriques et séries de Taylor*,
  *Acta Math.* **30** (1906), 335–400, and also from the numerical-value transcendence results of
  A. J. Kempner, *On Transcendental Numbers*, *Trans. Amer. Math. Soc.* **17**(4) (1916),
  476–482, and K. Mahler, *Arithmetische Eigenschaften der Lösungen einer Klasse von
  Funktionalgleichungen*, *Math. Ann.* **101** (1929), 342–366).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ChristolAutomaticSeries

open scoped BigOperators

universe u v

/-! ### 1. Formal power series, Frobenius dilation, and P. Cartier operators -/

/-- Formal power series `∑_{n ≥ 0} (f.coeff n) X^n` over `R` equipped with Cauchy convolution,
wrapped as a one-field structure to avoid any instance collision with pointwise multiplication on
`ℕ → R`. -/
@[ext] structure FormalSeries (R : Type u) where
  /-- Coefficient of `X^n`. -/
  coeff : ℕ → R

/-- Computable commutative-ring structure on `FormalSeries R` under coefficientwise addition and
Cauchy convolution `(f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)`. -/
instance instCommRingFormalSeries {R : Type u} [CommRing R] : CommRing (FormalSeries R) where
  add f g := ⟨fun n => f.coeff n + g.coeff n⟩
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero := ⟨fun _ => 0⟩
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  nsmul n f := ⟨fun k => n • f.coeff k⟩
  nsmul_zero f := by ext n; exact zero_nsmul _
  nsmul_succ n f := by ext k; exact succ_nsmul _ _
  neg f := ⟨fun n => -f.coeff n⟩
  sub f g := ⟨fun n => f.coeff n - g.coeff n⟩
  sub_eq_add_neg a b := by ext n; exact sub_eq_add_neg _ _
  zsmul z f := ⟨fun k => z • f.coeff k⟩
  zsmul_zero' f := by ext n; exact zero_zsmul _
  zsmul_succ' n f := by
    ext k
    change ((n.succ : ℤ) • f.coeff k) = ((n : ℤ) • f.coeff k) + f.coeff k
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := by
    ext k
    change (Int.negSucc n • f.coeff k) = -(((n.succ : ℤ)) • f.coeff k)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel a := by ext n; exact neg_add_cancel _
  add_comm a b := by ext n; exact add_comm _ _
  mul f g := ⟨fun n => ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)⟩
  left_distrib a b c := by
    ext n
    change ∑ i ∈ Finset.range (n + 1), a.coeff i * (b.coeff (n - i) + c.coeff (n - i)) =
      (∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i)) +
        ∑ i ∈ Finset.range (n + 1), a.coeff i * c.coeff (n - i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => left_distrib _ _ _
  right_distrib a b c := by
    ext n
    change ∑ i ∈ Finset.range (n + 1), (a.coeff i + b.coeff i) * c.coeff (n - i) =
      (∑ i ∈ Finset.range (n + 1), a.coeff i * c.coeff (n - i)) +
        ∑ i ∈ Finset.range (n + 1), b.coeff i * c.coeff (n - i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => right_distrib _ _ _
  zero_mul a := by
    ext n
    change ∑ i ∈ Finset.range (n + 1), (0 : R) * a.coeff (n - i) = 0
    refine Finset.sum_eq_zero fun i _ => zero_mul _
  mul_zero a := by
    ext n
    change ∑ i ∈ Finset.range (n + 1), a.coeff i * (0 : R) = 0
    refine Finset.sum_eq_zero fun i _ => mul_zero _
  mul_assoc f g h := by
    ext n
    change
      ∑ i ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (i + 1), f.coeff j * g.coeff (i - j)) * h.coeff (n - i) =
        ∑ j ∈ Finset.range (n + 1),
          f.coeff j * ∑ k ∈ Finset.range (n - j + 1), g.coeff k * h.coeff (n - j - k)
    have hL :
        ∑ i ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (i + 1), f.coeff j * g.coeff (i - j)) * h.coeff (n - i) =
          ∑ p ∈ (Finset.range (n + 1)).sigma (fun i => Finset.range (i + 1)),
            f.coeff p.snd * g.coeff (p.fst - p.snd) * h.coeff (n - p.fst) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    have hR :
        ∑ j ∈ Finset.range (n + 1),
            f.coeff j * ∑ k ∈ Finset.range (n - j + 1), g.coeff k * h.coeff (n - j - k) =
          ∑ q ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (n - j + 1)),
            f.coeff q.fst * g.coeff q.snd * h.coeff (n - q.fst - q.snd) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    rw [hL, hR]
    refine Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ => (⟨p.snd, p.fst - p.snd⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ => (⟨q.fst + q.snd, q.fst⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have h1 : p.fst ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
      have h2 : p.snd ≤ p.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · dsimp only; omega
      · dsimp only; omega
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
      have h1 : q.fst ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
      have h2 : q.snd ≤ n - q.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq2)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · dsimp only; omega
      · dsimp only; omega
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
      have h2 : p.snd ≤ p.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro q _
      exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have h1 : p.fst ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
      have h2 : p.snd ≤ p.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
      have hsub : n - p.snd - (p.fst - p.snd) = n - p.fst := by omega
      dsimp only
      rw [hsub]
  one := ⟨fun n => if n = 0 then 1 else 0⟩
  one_mul a := by
    ext n
    change ∑ i ∈ Finset.range (n + 1), (if i = 0 then (1 : R) else 0) * a.coeff (n - i) = a.coeff n
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, one_mul, Nat.sub_zero]
    · intro i _ hi
      simp only [hi, ↓reduceIte, zero_mul]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos n)))
  mul_one a := by
    ext n
    change ∑ i ∈ Finset.range (n + 1), a.coeff i * (if n - i = 0 then (1 : R) else 0) = a.coeff n
    rw [Finset.sum_eq_single n]
    · simp only [Nat.sub_self, ↓reduceIte, mul_one]
    · intro i hi hne
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : n - i ≠ 0 := by omega
      simp only [hsub, ↓reduceIte, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  mul_comm f g := by
    ext n
    change ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) =
      ∑ i ∈ Finset.range (n + 1), g.coeff i * f.coeff (n - i)
    rw [← Finset.sum_range_reflect (fun i => f.coeff i * g.coeff (n - i)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub1 : n + 1 - 1 - i = n - i := by omega
    have hsub2 : n - (n - i) = i := by omega
    rw [hsub1, hsub2, mul_comm]

/-- Coefficient of `X^n` in the zero formal series. -/
@[simp] theorem formalSeries_coeff_zero {R : Type u} [CommRing R] (n : ℕ) :
    (0 : FormalSeries R).coeff n = 0 := rfl

/-- Coefficient of `X^n` in the unit formal series `1`. -/
@[simp] theorem formalSeries_coeff_one {R : Type u} [CommRing R] (n : ℕ) :
    (1 : FormalSeries R).coeff n = if n = 0 then 1 else 0 := rfl

/-- Coefficient of `X^n` in the sum of two formal series. -/
@[simp] theorem formalSeries_coeff_add {R : Type u} [CommRing R] (f g : FormalSeries R) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

/-- Coefficient of `X^n` in the negation of a formal series. -/
@[simp] theorem formalSeries_coeff_neg {R : Type u} [CommRing R] (f : FormalSeries R) (n : ℕ) :
    (-f).coeff n = -f.coeff n := rfl

/-- Coefficient of `X^n` in the difference of two formal series. -/
@[simp] theorem formalSeries_coeff_sub {R : Type u} [CommRing R] (f g : FormalSeries R) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

/-- Coefficient of `X^n` in the Cauchy product of two formal series. -/
@[simp] theorem formalSeries_coeff_mul {R : Type u} [CommRing R] (f g : FormalSeries R) (n : ℕ) :
    (f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) := rfl

private theorem coeff_sum {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    (F : ι → FormalSeries R) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  let : DecidableEq ι := Classical.decEq ι
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, formalSeries_coeff_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, formalSeries_coeff_add, ih]

private theorem poly_eval₂_sum {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : S) {ι : Type*} (s : Finset ι) (F : ι → Polynomial R) :
    Polynomial.eval₂ φ x (∑ i ∈ s, F i) = ∑ i ∈ s, Polynomial.eval₂ φ x (F i) := by
  let : DecidableEq ι := Classical.decEq ι
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, Polynomial.eval₂_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih]

/-- For every integral domain `R`, `FormalSeries R` is an integral domain. -/
instance instIsDomainFormalSeries {R : Type u} [CommRing R] [IsDomain R] :
    IsDomain (FormalSeries R) := by
  have hnt : Nontrivial (FormalSeries R) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h0 := congrArg (fun s : FormalSeries R => s.coeff 0) h
    rw [formalSeries_coeff_zero, formalSeries_coeff_one] at h0
    simp only [↓reduceIte] at h0
    exact zero_ne_one h0
  have hnz : NoZeroDivisors (FormalSeries R) := by
    refine ⟨fun {f g} hfg => ?_⟩
    by_contra hne
    push Not at hne
    rcases hne with ⟨hf, hg⟩
    let : DecidablePred fun n => f.coeff n ≠ 0 := Classical.decPred _
    let : DecidablePred fun n => g.coeff n ≠ 0 := Classical.decPred _
    have hf' : ∃ n, f.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (FormalSeries.ext (funext fun n => hall n))
    have hg' : ∃ n, g.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (FormalSeries.ext (funext fun n => hall n))
    let i0 := Nat.find hf'
    let j0 := Nat.find hg'
    have hi0 : f.coeff i0 ≠ 0 := Nat.find_spec hf'
    have hj0 : g.coeff j0 ≠ 0 := Nat.find_spec hg'
    have hcoeff : (f * g).coeff (i0 + j0) = f.coeff i0 * g.coeff j0 := by
      rw [formalSeries_coeff_mul, Finset.sum_eq_single i0]
      · simp only [Nat.add_sub_cancel_left]
      · intro i hi hne_i
        have hle : i ≤ i0 + j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · have hfz : f.coeff i = 0 := by
            by_contra hnz_i
            exact Nat.find_min hf' hlt hnz_i
          rw [hfz, zero_mul]
        · have hgz : g.coeff (i0 + j0 - i) = 0 := by
            by_contra hnz_j
            exact Nat.find_min hg' (show i0 + j0 - i < j0 by omega) hnz_j
          rw [hgz, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    have hzero : (f * g).coeff (i0 + j0) = 0 := by rw [hfg, formalSeries_coeff_zero]
    rw [hcoeff] at hzero
    exact mul_ne_zero hi0 hj0 hzero
  exact NoZeroDivisors.to_isDomain _

/-- The indeterminate `X` in `FormalSeries R`. -/
@[expose] def seriesX {R : Type u} [CommRing R] : FormalSeries R :=
  ⟨fun n => if n = 1 then 1 else 0⟩

private theorem coeff_seriesX_pow {R : Type u} [CommRing R] (r n : ℕ) :
    (seriesX (R := R) ^ r).coeff n = if n = r then 1 else 0 := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero, formalSeries_coeff_one]
  | succ r ih =>
    rw [pow_succ, formalSeries_coeff_mul]
    by_cases hn : n = r + 1
    · subst hn
      rw [Finset.sum_eq_single r]
      · rw [ih r]
        have hsub : r + 1 - r = 1 := by omega
        simp only [↓reduceIte, seriesX, hsub, mul_one]
      · intro i _ hne
        rw [ih i]
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ih i]
      by_cases hi : i = r
      · subst hi
        have hsub : n - i ≠ 1 := by omega
        simp only [↓reduceIte, seriesX, hsub, mul_zero]
      · simp only [hi, ↓reduceIte, zero_mul]

private theorem coeff_seriesX_pow_mul {R : Type u} [CommRing R] (r : ℕ) (h : FormalSeries R)
    (n : ℕ) :
    (seriesX ^ r * h).coeff n = if r ≤ n then h.coeff (n - r) else 0 := by
  rw [formalSeries_coeff_mul]
  by_cases hr : r ≤ n
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [coeff_seriesX_pow, ↓reduceIte, one_mul]
    · intro i _ hne
      simp only [coeff_seriesX_pow, hne, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : i ≠ r := by omega
    simp only [coeff_seriesX_pow, hne, ↓reduceIte, zero_mul]

/-- Injective ring homomorphism embedding `Polynomial R` into `FormalSeries R`. -/
noncomputable def polyToSeries {R : Type u} [CommRing R] : Polynomial R →+* FormalSeries R where
  toFun p := ⟨p.coeff⟩
  map_one' := by
    ext n
    change (1 : Polynomial R).coeff n = if n = 0 then 1 else 0
    exact Polynomial.coeff_one
  map_mul' p q := by
    ext n
    change (p * q).coeff n = ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i)
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n]
  map_zero' := by
    ext n
    exact Polynomial.coeff_zero n
  map_add' p q := by
    ext n
    exact Polynomial.coeff_add p q n

/-- Coefficient specification, indeterminate compatibility, and injectivity of `polyToSeries`. -/
theorem polyToSeries_spec {R : Type u} [CommRing R] :
    (∀ (p : Polynomial R) (n : ℕ), (polyToSeries p).coeff n = p.coeff n) ∧
    polyToSeries (Polynomial.X : Polynomial R) = seriesX ∧
    Function.Injective (polyToSeries (R := R)) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · ext n
    change (Polynomial.X : Polynomial R).coeff n = if n = 1 then 1 else 0
    rw [Polynomial.coeff_X]
    by_cases hn : n = 1
    · simp only [hn, ↓reduceIte]
    · have hn' : 1 ≠ n := Ne.symm hn
      simp only [hn, hn', ↓reduceIte]
  · intro p q hpq
    ext n
    exact congrArg (fun s => s.coeff n) hpq

/-- Exponent dilation `f(X^m)` inserting zeros at all indices not divisible by `m`. -/
@[expose] def seriesDilate {R : Type u} [Zero R] (m : ℕ) (f : FormalSeries R) : FormalSeries R :=
  ⟨fun n => if m ∣ n then f.coeff (n / m) else 0⟩

private theorem coeff_pow_eq_of_eq_le {R : Type u} [CommRing R] (f g : FormalSeries R)
    (m N : ℕ) (hfg : ∀ i ≤ N, f.coeff i = g.coeff i) :
    ∀ i ≤ N, (f ^ m).coeff i = (g ^ m).coeff i := by
  induction m with
  | zero =>
    intro i _
    rw [pow_zero, pow_zero]
  | succ m ih =>
    intro i hi
    rw [pow_succ, pow_succ, formalSeries_coeff_mul, formalSeries_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ih j (le_trans hjle hi), hfg (i - j) (le_trans (Nat.sub_le i j) hi)]

private theorem coeff_pow_prime {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (g : FormalSeries F) (n : ℕ) :
    (g ^ p).coeff n = if p ∣ n then (g.coeff (n / p)) ^ p else 0 := by
  let P : Polynomial F := ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (g.coeff m)
  have hP : ∀ i ≤ n, (polyToSeries P).coeff i = g.coeff i := by
    intro i hi
    change P.coeff i = g.coeff i
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
    · intro m _ hm
      simp only [Polynomial.coeff_monomial_apply, hm, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have htrunc := coeff_pow_eq_of_eq_le g (polyToSeries P) p n (fun i hi => (hP i hi).symm) n
    (le_refl n)
  rw [htrunc, ← map_pow]
  change (P ^ p).coeff n = _
  have hPpow : P ^ p = ∑ m ∈ Finset.range (n + 1), Polynomial.monomial (m * p) (g.coeff m ^ p) := by
    dsimp only [P]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.monomial_pow]
  rw [hPpow, Polynomial.finsetSum_coeff]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ↓reduceIte]
    have hdiv_le : n / p ≤ n := Nat.div_le_self n p
    rw [Finset.sum_eq_single (n / p)]
    · have hmul : n / p * p = n := Nat.div_mul_cancel hdvd
      simp only [Polynomial.coeff_monomial_apply, hmul, ↓reduceIte]
    · intro m _ hm
      have hne : m * p ≠ n := by
        intro heq
        apply hm
        rw [← heq, Nat.mul_div_cancel m hp_pos]
      simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_le)))
  · simp only [hdvd, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : m * p ≠ n := by
      intro heq
      exact hdvd ⟨m, by rw [← heq, mul_comm]⟩
    simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]

private theorem coeff_pow_prime_pow {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (f : FormalSeries F) (t n : ℕ) :
    (f ^ (p ^ t)).coeff n = if p ^ t ∣ n then (f.coeff (n / p ^ t)) ^ (p ^ t) else 0 := by
  induction t generalizing n with
  | zero =>
    simp only [pow_zero, pow_one, one_dvd, ↓reduceIte, Nat.div_one]
  | succ t ih =>
    conv_lhs => rw [pow_succ, pow_mul]
    rw [coeff_pow_prime p]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    by_cases hpn : p ∣ n
    · simp only [hpn, ↓reduceIte]
      rw [ih (n / p)]
      have hdvd_iff : p ^ t ∣ n / p ↔ p ^ (t + 1) ∣ n := by
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨c, ?_⟩
          calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
            _ = p * (p ^ t * c) := by rw [hc]
            _ = p ^ (t + 1) * c := by rw [pow_succ', mul_assoc]
        · rintro ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have h1 : n = p * (p ^ t * c) := by rw [hc, pow_succ', mul_assoc]
          rw [h1, Nat.mul_div_right _ hp_pos]
      by_cases hpt : p ^ t ∣ n / p
      · have hpt1 : p ^ (t + 1) ∣ n := hdvd_iff.mp hpt
        simp only [hpt, hpt1, ↓reduceIte]
        rw [← pow_mul, ← pow_succ, Nat.div_div_eq_div_mul, mul_comm p (p ^ t), ← pow_succ]
      · have hpt1 : ¬ p ^ (t + 1) ∣ n := fun h => hpt (hdvd_iff.mpr h)
        simp only [hpt, hpt1, ↓reduceIte, zero_pow (Nat.ne_of_gt hp_pos)]
    · have hpt1 : ¬ p ^ (t + 1) ∣ n := fun h =>
        hpn (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero t)) h)
      simp only [hpn, hpt1, ↓reduceIte]

/-- Iterated Frobenius identity `f(X)^(q^k) = f(X^(q^k))` on `FormalSeries F` over every finite
field `F` of cardinality `q = Fintype.card F` (including non-prime fields `𝔽_{p^e}`) and all
`k : ℕ` (including `k = 0` and `f = 0`). -/
theorem formalSeries_pow_card_pow_eq_dilate {F : Type u} [Field F] [Fintype F]
    (f : FormalSeries F) (k : ℕ) :
    f ^ (Fintype.card F ^ k) = seriesDilate (Fintype.card F ^ k) f := by
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  obtain ⟨e, hp_prime, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have hpow_fix : ∀ (j : ℕ) (a : F), a ^ (Fintype.card F ^ j) = a := by
    intro j a
    induction j with
    | zero => simp only [pow_zero, pow_one]
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have hqk : Fintype.card F ^ k = p ^ ((e : ℕ) * k) := by
    rw [hcard, pow_mul]
  ext n
  rw [hqk, coeff_pow_prime_pow p f ((e : ℕ) * k) n, ← hqk]
  dsimp only [seriesDilate]
  by_cases hdvd : Fintype.card F ^ k ∣ n
  · simp only [hdvd, ↓reduceIte, hpow_fix]
  · simp only [hdvd, ↓reduceIte]

/-- P. Cartier's section operator `Λ_{q, r}(f) = ∑_{n ≥ 0} f_{q n + r} X^n`. -/
@[expose] def cartierOp {R : Type u} (q r : ℕ) (f : FormalSeries R) : FormalSeries R :=
  ⟨fun n => f.coeff (q * n + r)⟩

/-- Iterated Cartier operator `Λ_{q, k, r}(f) = ∑_{n ≥ 0} f_{q^k n + r} X^n`. -/
@[expose] def cartierIter {R : Type u} (q k r : ℕ) (f : FormalSeries R) : FormalSeries R :=
  ⟨fun n => f.coeff (q ^ k * n + r)⟩

private theorem cartierOp_zero {R : Type u} [CommRing R] (q r : ℕ) :
    cartierOp q r (0 : FormalSeries R) = 0 := by
  ext n; rfl

private theorem cartierOp_sum {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    (q r : ℕ) (F : ι → FormalSeries R) :
    cartierOp q r (∑ i ∈ s, F i) = ∑ i ∈ s, cartierOp q r (F i) := by
  ext n
  simp only [cartierOp, coeff_sum]

/-- Exact `q`-section decomposition, Frobenius semi-linearity `Λ_{q, r}(g^q * h) = g * Λ_{q, r}(h)`,
and least-significant-digit iterated composition law for Cartier operators over any finite field
`F` of cardinality `q = Fintype.card F`. -/
theorem cartierOp_section_semilinear_and_iter {F : Type u} [Field F] [Fintype F] :
    let q := Fintype.card F
    (∀ f : FormalSeries F,
      f = ∑ r ∈ Finset.range q, seriesX ^ r * cartierOp q r f ^ q) ∧
    (∀ (k : ℕ) (f : FormalSeries F),
      f = ∑ r ∈ Finset.range (q ^ k), seriesX ^ r * cartierIter q k r f ^ (q ^ k)) ∧
    (∀ (r : ℕ) (_ : r < q) (g h : FormalSeries F),
      cartierOp q r (g ^ q * h) = g * cartierOp q r h) ∧
    (∀ (k r s : ℕ) (f : FormalSeries F),
      cartierOp q s (cartierIter q k r f) = cartierIter q (k + 1) (q ^ k * s + r) f) := by
  dsimp only
  set q := Fintype.card F with hq_def
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : 0 < q := by omega
  have hiter_sec : ∀ (k : ℕ) (f : FormalSeries F),
      f = ∑ r ∈ Finset.range (q ^ k), seriesX ^ r * cartierIter q k r f ^ (q ^ k) := by
    intro k f
    have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
    ext n
    rw [coeff_sum, Finset.sum_eq_single (n % q ^ k)]
    · rw [coeff_seriesX_pow_mul, formalSeries_pow_card_pow_eq_dilate, ← hq_def]
      have hrem_le : n % q ^ k ≤ n := Nat.mod_le n (q ^ k)
      have hsub_eq : n - n % q ^ k = q ^ k * (n / q ^ k) := by
        have hdm := Nat.div_add_mod n (q ^ k)
        omega
      simp only [hrem_le, ↓reduceIte, seriesDilate, hsub_eq, dvd_mul_right,
        Nat.mul_div_right _ hqk_pos, cartierIter, Nat.div_add_mod]
    · intro r hr hne
      have hrlt : r < q ^ k := Finset.mem_range.mp hr
      rw [coeff_seriesX_pow_mul, formalSeries_pow_card_pow_eq_dilate, ← hq_def]
      by_cases hle : r ≤ n
      · simp only [hle, ↓reduceIte, seriesDilate]
        have hndvd : ¬ q ^ k ∣ n - r := by
          rintro ⟨t, ht⟩
          have hn_eq : n = q ^ k * t + r := by omega
          apply hne
          rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
        simp only [hndvd, ↓reduceIte]
      · simp only [hle, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.mod_lt n hqk_pos)))
  refine ⟨?_, hiter_sec, ?_, ?_⟩
  · intro f
    simpa only [pow_one, cartierIter, cartierOp] using hiter_sec 1 f
  · intro r hr g h
    ext n
    have hgq : g ^ q = seriesDilate q g := by
      simpa only [pow_one, ← hq_def] using formalSeries_pow_card_pow_eq_dilate g 1
    simp only [cartierOp, hgq, formalSeries_coeff_mul]
    have hfilt :
        ∑ i ∈ Finset.range (q * n + r + 1),
            (seriesDilate q g).coeff i * h.coeff (q * n + r - i) =
          ∑ i ∈ (Finset.range (q * n + r + 1)).filter (fun i => q ∣ i),
            (seriesDilate q g).coeff i * h.coeff (q * n + r - i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [seriesDilate]
      by_cases hd : q ∣ i
      · simp only [hd, ↓reduceIte]
      · simp only [hd, ↓reduceIte, zero_mul]
    rw [hfilt]
    refine Finset.sum_nbij'
      (fun i => i / q)
      (fun j => q * j)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hd⟩
      have hle : i ≤ q * n + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      rcases hd with ⟨j, rfl⟩
      have hjl : j ≤ n := by nlinarith
      rw [Nat.mul_div_right j hq_pos]
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjl)
    · intro j hj
      have hjl : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨j, rfl⟩⟩
      nlinarith
    · intro i hi
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).right
    · intro j _
      exact Nat.mul_div_right j hq_pos
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hd⟩
      have hle : i ≤ q * n + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      rcases hd with ⟨j, rfl⟩
      have hjl : j ≤ n := by nlinarith
      have hsub : q * n + r - q * j = q * (n - j) + r := by
        have h1 : q * j ≤ q * n := Nat.mul_le_mul_left q hjl
        rw [Nat.mul_sub_left_distrib]
        omega
      simp only [seriesDilate, dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ hq_pos, hsub]
  · intro k r s f
    ext n
    simp only [cartierOp, cartierIter]
    congr 1
    ring

/-! ### 2. Christol–Kamae–Mendès France–Rauzy (1979/1980) 4-way algebraicity theorem -/

/-- Evaluation of a polynomial `P ∈ R[X][Y]` at a formal power series `f ∈ R[[X]]`. -/
@[expose] noncomputable def evalSeriesPoly {R : Type u} [CommRing R]
    (P : Polynomial (Polynomial R)) (f : FormalSeries R) : FormalSeries R :=
  Polynomial.eval₂ polyToSeries f P

/-- `f ∈ R[[X]]` is algebraic over `R[X]` if `P(X, f(X)) = 0` for some nonzero `P ∈ R[X][Y]`. -/
@[expose] def IsAlgebraicSeries {R : Type u} [CommRing R] (f : FormalSeries R) : Prop :=
  ∃ P : Polynomial (Polynomial R), P ≠ 0 ∧ evalSeriesPoly P f = 0

/-- `f ∈ F[[X]]` satisfies a nontrivial Ore `q`-linearized algebraic relation
`∑_{i = 0}^m c_i(X) f(X)^(q^i) = 0` with `c_i ∈ F[X]` not all zero (`q = Fintype.card F`). -/
@[expose] def IsOreAlgebraicSeries {F : Type u} [Field F] [Fintype F] (f : FormalSeries F) : Prop :=
  ∃ (m : ℕ) (c : Fin (m + 1) → Polynomial F),
    (∃ i : Fin (m + 1), c i ≠ 0) ∧
    ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (Fintype.card F ^ i.val) = 0

/-- The `q`-kernel of `f : FormalSeries R`: all decimated coefficient sequences
`n ↦ f.coeff (q^k * n + r)` with `k : ℕ` and `r < q^k`. -/
@[expose] def seriesQKernel {R : Type u} (q : ℕ) (f : FormalSeries R) : Set (ℕ → R) :=
  {g : ℕ → R | ∃ k r : ℕ, r < q ^ k ∧ g = fun n => f.coeff (q ^ k * n + r)}

/-- Canonical least-significant-first base-`q` digit list of `n : ℕ` (`q ≥ 2`, `[]` for `n = 0`). -/
@[expose] def natDigitsLSD (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : List (Fin q) :=
  Nat.rec (motive := fun _ => ℕ → List (Fin q))
    (fun _ => [])
    (fun _ ih m =>
      match m with
      | 0 => []
      | k + 1 =>
        ⟨(k + 1) % q, Nat.mod_lt (k + 1) (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
          ih ((k + 1) / q))
    n n

private theorem natDigitsLSD_rec_indep (q : ℕ) (hq : 2 ≤ q) :
    ∀ fuel1 fuel2 m : ℕ, m ≤ fuel1 → m ≤ fuel2 →
      Nat.rec (motive := fun _ => ℕ → List (Fin q))
        (fun _ => [])
        (fun _ ih t =>
          match t with
          | 0 => []
          | k + 1 =>
            ⟨(k + 1) % q, Nat.mod_lt (k + 1) (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
              ih ((k + 1) / q))
        fuel1 m =
      Nat.rec (motive := fun _ => ℕ → List (Fin q))
        (fun _ => [])
        (fun _ ih t =>
          match t with
          | 0 => []
          | k + 1 =>
            ⟨(k + 1) % q, Nat.mod_lt (k + 1) (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
              ih ((k + 1) / q))
        fuel2 m := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 m hm1 _
    have hm0 : m = 0 := by omega
    subst hm0
    cases fuel2 <;> rfl
  | succ f1 ih =>
    intro fuel2 m hm1 hm2
    cases m with
    | zero =>
      cases fuel2 <;> rfl
    | succ k =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        have hlt : (k + 1) / q < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by omega)
        change _ :: _ = _ :: _
        congr 1
        exact ih f2 ((k + 1) / q) (by omega) (by omega)

private def evalDigitsBase (q : ℕ) : List (Fin q) → ℕ
  | [] => 0
  | d :: ds => d.val + q * evalDigitsBase q ds

private theorem sum_digits_eq_evalDigitsBase (q : ℕ) (ds : List (Fin q)) :
    ∑ i : Fin ds.length, (ds[i.val]).val * q ^ i.val = evalDigitsBase q ds := by
  induction ds with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, evalDigitsBase]
  | cons d ds ih =>
    change ∑ i : Fin (ds.length + 1), ((d :: ds)[i.val]).val * q ^ i.val =
      evalDigitsBase q (d :: ds)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, evalDigitsBase]
    have hmul :
        ∑ j : Fin ds.length, (ds[j.val]).val * q ^ (j.val + 1) =
          q * ∑ j : Fin ds.length, (ds[j.val]).val * q ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    rw [hmul, ih]

/-- Exact recurrence and base-`q` evaluation law pinning `natDigitsLSD`. -/
theorem natDigitsLSD_spec (q : ℕ) (hq : 2 ≤ q) :
    natDigitsLSD q hq 0 = [] ∧
    (∀ n : ℕ, 1 ≤ n →
      natDigitsLSD q hq n =
        ⟨n % q, Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
          natDigitsLSD q hq (n / q)) ∧
    ∀ n : ℕ,
      let ds := natDigitsLSD q hq n
      ∑ i : Fin ds.length, (ds[i.val]).val * q ^ i.val = n := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      natDigitsLSD q hq n =
        ⟨n % q, Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
          natDigitsLSD q hq (n / q) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      have hlt : (m + 1) / q < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      change _ :: _ = _ :: _
      congr 1
      exact natDigitsLSD_rec_indep q hq m ((m + 1) / q) ((m + 1) / q) (by omega) (le_refl _)
  refine ⟨rfl, hrec, ?_⟩
  intro n
  dsimp only
  rw [sum_digits_eq_evalDigitsBase]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [hrec (m + 1) (Nat.succ_pos m)]
      dsimp only [evalDigitsBase]
      have hdiv_lt : (m + 1) / q < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      rw [ih ((m + 1) / q) hdiv_lt, add_comm, Nat.div_add_mod]

/-- Deterministic finite automaton with output (DFAO) reading base-`q` digits least-significant
first, with trailing-zero output invariance `zero_out` so arbitrary zero-padding of base-`q`
expansions produces the identical output value. -/
structure FiniteLSDAutomaton (q : ℕ) (hq : 2 ≤ q) (α : Type u) (S : Type v) where
  /-- Initial state. -/
  start : S
  /-- Transition function consuming one base-`q` digit. -/
  step : S → Fin q → S
  /-- Output value attached to each state. -/
  out : S → α
  /-- Trailing-zero output invariance ensuring padding-independent base-`q` evaluation. -/
  zero_out : ∀ s : S, out (step s ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩) = out s

/-- Output of an LSD `q`-DFAO on an arbitrary base-`q` digit stream `ds`. -/
@[expose] def FiniteLSDAutomaton.evalDigits {q : ℕ} {hq : 2 ≤ q} {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton q hq α S) (ds : List (Fin q)) : α :=
  A.out (ds.foldl A.step A.start)

/-- Output of an LSD `q`-DFAO on `n : ℕ`, invariant under appending any number of trailing `0`s. -/
@[expose] def FiniteLSDAutomaton.evalNat {q : ℕ} {hq : 2 ≤ q} {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton q hq α S) (n : ℕ) : α :=
  A.evalDigits (natDigitsLSD q hq n)

/-- Trailing-zero padding invariance: appending `t` zero digits never alters `evalDigits`. -/
theorem FiniteLSDAutomaton.evalDigits_append_zeros {q : ℕ} {hq : 2 ≤ q} {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton q hq α S) (ds : List (Fin q)) (t : ℕ) :
    A.evalDigits (ds ++ List.replicate t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩) =
      A.evalDigits ds := by
  induction t with
  | zero =>
    simp only [List.replicate_zero, List.append_nil]
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    dsimp only [FiniteLSDAutomaton.evalDigits] at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, A.zero_out]
    exact ih

/-- A sequence `a : ℕ → α` is `q`-automatic (`q ≥ 2`) if some finite-state LSD `q`-DFAO computes
`a n` for every `n : ℕ`. -/
@[expose] def IsQAutomatic (q : ℕ) (hq : 2 ≤ q) {α : Type u} (a : ℕ → α) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (A : FiniteLSDAutomaton q hq α S),
    ∀ n : ℕ, A.evalNat n = a n

private noncomputable def cartierPoly {R : Type u} [CommRing R] (q r : ℕ) (p : Polynomial R) :
    Polynomial R :=
  ∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.monomial n (p.coeff (q * n + r))

private theorem coeff_cartierPoly {R : Type u} [CommRing R] {q : ℕ} (hq : 1 ≤ q) (r : ℕ)
    (p : Polynomial R) (n : ℕ) :
    (cartierPoly q r p).coeff n = p.coeff (q * n + r) := by
  dsimp only [cartierPoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ≤ p.natDegree
  · rw [Finset.sum_eq_single n]
    · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
    · intro m _ hm
      simp only [Polynomial.coeff_monomial_apply, hm, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · have hlt : p.natDegree < q * n + r := by nlinarith
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hml : m ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hne : m ≠ n := by omega
    simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]

private theorem polyToSeries_cartierPoly {R : Type u} [CommRing R] {q : ℕ} (hq : 1 ≤ q) (r : ℕ)
    (p : Polynomial R) :
    polyToSeries (cartierPoly q r p) = cartierOp q r (polyToSeries p) := by
  ext n
  exact coeff_cartierPoly hq r p n

private theorem natDegree_cartierPoly_le {R : Type u} [CommRing R] {q : ℕ} (hq : 1 ≤ q) (r B : ℕ)
    (p : Polynomial R) (hp : p.natDegree ≤ q * B) :
    (cartierPoly q r p).natDegree ≤ B := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_cartierPoly hq]
  have hlt : p.natDegree < q * n + r := by nlinarith
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

private theorem exists_cartierPoly_ne_zero {R : Type u} [CommRing R] {q : ℕ} (hq : 1 ≤ q)
    {p : Polynomial R} (hp : p ≠ 0) :
    ∃ r < q, cartierPoly q r p ≠ 0 := by
  have hex : ∃ n, p.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun n => hall n))
  rcases hex with ⟨n, hn⟩
  refine ⟨n % q, Nat.mod_lt n (by omega), fun hzero => hn ?_⟩
  have h := congrArg (fun f => f.coeff (n / q)) hzero
  rw [coeff_cartierPoly hq, Polynomial.coeff_zero, Nat.div_add_mod] at h
  exact h

private theorem ore_coeff_zero_descent {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} :
    ∀ (k : ℕ) (m : ℕ) (c : Fin (m + 1) → Polynomial F) (i0 : Fin (m + 1)),
      i0.val = k → c i0 ≠ 0 → (∀ j : Fin (m + 1), j.val < k → c j = 0) →
      ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (Fintype.card F ^ i.val) = 0 →
      ∃ (m' : ℕ) (c' : Fin (m' + 1) → Polynomial F),
        c' 0 ≠ 0 ∧ ∑ i : Fin (m' + 1), polyToSeries (c' i) * f ^ (Fintype.card F ^ i.val) = 0 := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hsemilin := (cartierOp_section_semilinear_and_iter (F := F)).right.right.left
  intro k
  induction k with
  | zero =>
    intro m c i0 hi0 hci0 _ hsum
    have h0 : i0 = 0 := Fin.ext hi0
    rw [h0] at hci0
    exact ⟨m, c, hci0, hsum⟩
  | succ k ih =>
    intro m c i0 hi0 hci0 hlt hsum
    cases m with
    | zero =>
      have := i0.isLt
      omega
    | succ m' =>
      obtain ⟨r0, hr0, hcp_ne⟩ := exists_cartierPoly_ne_zero hq1 hci0
      let c' : Fin (m' + 1) → Polynomial F := fun j => cartierPoly q r0 (c j.succ)
      have hc0 : c 0 = 0 := hlt 0 (Nat.succ_pos k)
      have hsum' : ∑ j : Fin (m' + 1), polyToSeries (c' j) * f ^ (q ^ j.val) = 0 := by
        have happ : cartierOp q r0
            (∑ i : Fin (m' + 2), polyToSeries (c i) * f ^ (q ^ i.val)) = 0 := by
          rw [hsum, cartierOp_zero]
        rw [Fin.sum_univ_succ, hc0, map_zero, zero_mul, zero_add, cartierOp_sum] at happ
        rw [← happ]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow : f ^ (q ^ j.succ.val) = (f ^ (q ^ j.val)) ^ q := by
          rw [Fin.val_succ, pow_succ, pow_mul]
        rw [hpow, mul_comm (polyToSeries (c j.succ)), hsemilin r0 hr0,
          ← polyToSeries_cartierPoly hq1 r0 (c j.succ), mul_comm]
      have hk_lt : k < m' + 1 := by
        have := i0.isLt
        omega
      let i0' : Fin (m' + 1) := ⟨k, hk_lt⟩
      have hi0'_succ : i0'.succ = i0 := Fin.ext (by simp only [Fin.val_succ, i0', hi0])
      have hci0' : c' i0' ≠ 0 := by
        dsimp only [c']
        rw [hi0'_succ]
        exact hcp_ne
      have hlt' : ∀ j : Fin (m' + 1), j.val < k → c' j = 0 := by
        intro j hj
        have hzero : c j.succ = 0 := hlt j.succ (by simp only [Fin.val_succ]; omega)
        dsimp only [c', cartierPoly]
        rw [hzero]
        refine Finset.sum_eq_zero fun n _ => ?_
        simp only [Polynomial.coeff_zero, Polynomial.monomial_zero_right]
      exact ih m' c' i0' rfl hci0' hlt' hsum'

/-- Ore leading-coefficient normalization (via Cartier section descent): every Ore `q`-linearized
series over a finite field `F` satisfies an Ore `q`-linearized relation with `c 0 ≠ 0` (handling
inseparable algebraic equations cleanly without field extensions or derivatives). -/
theorem isOreAlgebraicSeries_exists_coeff_zero_ne_zero {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} (hf : IsOreAlgebraicSeries f) :
    ∃ (m : ℕ) (c : Fin (m + 1) → Polynomial F),
      c 0 ≠ 0 ∧ ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (Fintype.card F ^ i.val) = 0 := by
  rcases hf with ⟨m, c, ⟨i, hi⟩, hsum⟩
  let : DecidablePred fun n : ℕ => ∃ h : n < m + 1, c ⟨n, h⟩ ≠ 0 := Classical.decPred _
  have hex : ∃ n : ℕ, ∃ h : n < m + 1, c ⟨n, h⟩ ≠ 0 := ⟨i.val, i.isLt, hi⟩
  let k := Nat.find hex
  obtain ⟨hk_lt, hck⟩ := Nat.find_spec hex
  have hmin : ∀ j : Fin (m + 1), j.val < k → c j = 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex hj ⟨j.isLt, hne⟩
  exact ore_coeff_zero_descent k m c ⟨k, hk_lt⟩ rfl hck hmin hsum

private theorem polyToSeries_maps_nonZeroDivisors {F : Type u} [Field F] :
    nonZeroDivisors (Polynomial F) ≤
      Submonoid.comap (polyToSeries (R := F)).toMonoidHom (nonZeroDivisors (FormalSeries F)) := by
  intro x hx
  have hx' : x ≠ 0 := (mem_nonZeroDivisors_iff_ne_zero (M₀ := Polynomial F)).mp hx
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero (M₀ := FormalSeries F)]
  intro hzero
  exact hx' ((polyToSeries_spec (R := F)).right.right (by rw [map_zero]; exact hzero))

private noncomputable def polyFracToSeriesFrac {F : Type u} [Field F] :
    FractionRing (Polynomial F) →+* FractionRing (FormalSeries F) :=
  IsLocalization.map (FractionRing (FormalSeries F)) polyToSeries
    (polyToSeries_maps_nonZeroDivisors (F := F))

private theorem polyFracToSeriesFrac_algebraMap {F : Type u} [Field F] (p : Polynomial F) :
    polyFracToSeriesFrac (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) =
      algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) (polyToSeries p) := by
  dsimp only [polyFracToSeriesFrac]
  exact IsLocalization.map_eq (polyToSeries_maps_nonZeroDivisors (F := F)) p

private theorem clear_denominators_fin {F : Type u} [Field F] {m : ℕ}
    (a : Fin (m + 1) → FractionRing (Polynomial F)) :
    ∃ (D : Polynomial F) (c : Fin (m + 1) → Polynomial F),
      D ≠ 0 ∧
      ∀ i : Fin (m + 1),
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) (c i) =
          algebraMap (Polynomial F) (FractionRing (Polynomial F)) D * a i := by
  have hsurj : ∀ i : Fin (m + 1),
      ∃ p : Polynomial F, ∃ d : nonZeroDivisors (Polynomial F),
        IsLocalization.mk' (FractionRing (Polynomial F)) p d = a i := by
    intro i
    obtain ⟨⟨p, d⟩, hpd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial F)) (a i)
    exact ⟨p, d, hpd⟩
  choose num den hnd using hsurj
  let D : Polynomial F := ∏ j : Fin (m + 1), (den j).val
  have hD_ne : D ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact (mem_nonZeroDivisors_iff_ne_zero (M₀ := Polynomial F)).mp (den j).property
  let c : Fin (m + 1) → Polynomial F :=
    fun i => (∏ j ∈ Finset.univ.erase i, (den j).val) * num i
  refine ⟨D, c, hD_ne, fun i => ?_⟩
  have hmul_den :
      algebraMap (Polynomial F) (FractionRing (Polynomial F)) (den i).val * a i =
        algebraMap (Polynomial F) (FractionRing (Polynomial F)) (num i) := by
    rw [← hnd i]
    exact IsLocalization.mk'_spec' (FractionRing (Polynomial F)) (num i) (den i)
  have hD_split : D = (∏ j ∈ Finset.univ.erase i, (den j).val) * (den i).val := by
    dsimp only [D]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j : Fin (m + 1) => (den j).val)
      (Finset.mem_univ i)]
  dsimp only [c]
  rw [hD_split, map_mul, map_mul, mul_assoc, hmul_den]

private theorem algebraMap_series_eval {F : Type u} [Field F]
    (P : Polynomial (Polynomial F)) (f : FormalSeries F) :
    let : Algebra (FractionRing (Polynomial F)) (FractionRing (FormalSeries F)) :=
      (polyFracToSeriesFrac (F := F)).toAlgebra
    Polynomial.aeval (algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) f)
        (P.map (algebraMap (Polynomial F) (FractionRing (Polynomial F)))) =
      algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) (evalSeriesPoly P f) := by
  dsimp only
  let : Algebra (FractionRing (Polynomial F)) (FractionRing (FormalSeries F)) :=
    (polyFracToSeriesFrac (F := F)).toAlgebra
  have hcomp :
      (algebraMap (FractionRing (Polynomial F)) (FractionRing (FormalSeries F))).comp
          (algebraMap (Polynomial F) (FractionRing (Polynomial F))) =
        (algebraMap (FormalSeries F) (FractionRing (FormalSeries F))).comp polyToSeries :=
    RingHom.ext fun p => polyFracToSeriesFrac_algebraMap p
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact (Polynomial.hom_eval₂ P polyToSeries
    (algebraMap (FormalSeries F) (FractionRing (FormalSeries F))) f).symm

private theorem exists_poly_rel_of_mem_finset_span {F : Type u} [Field F] {N : ℕ}
    (t : Finset (FractionRing (FormalSeries F))) (ht : t.card ≤ N)
    (g : Fin (N + 1) → FormalSeries F)
    (hmem :
      let : Algebra (FractionRing (Polynomial F)) (FractionRing (FormalSeries F)) :=
        (polyFracToSeriesFrac (F := F)).toAlgebra
      ∀ i : Fin (N + 1),
        algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) (g i) ∈
          Submodule.span (FractionRing (Polynomial F)) (t : Set (FractionRing (FormalSeries F)))) :
    ∃ c : Fin (N + 1) → Polynomial F,
      (∃ i : Fin (N + 1), c i ≠ 0) ∧
      ∑ i : Fin (N + 1), polyToSeries (c i) * g i = 0 := by
  let K := FractionRing (Polynomial F)
  let L := FractionRing (FormalSeries F)
  let : Algebra K L := (polyFracToSeriesFrac (F := F)).toAlgebra
  let W : Submodule K L := Submodule.span K (t : Set L)
  have hfin_W : Module.Finite K W := Module.Finite.span_of_finite K t.finite_toSet
  have hrank_le : Module.finrank K W ≤ N :=
    le_trans (finrank_span_finset_le_card (R := K) t) ht
  let v : Fin (N + 1) → W := fun i => ⟨algebraMap (FormalSeries F) L (g i), hmem i⟩
  have hnot_ind : ¬ LinearIndependent K v := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_ind
  rcases hnot_ind with ⟨a, hsum_a, i0, ha_i0⟩
  obtain ⟨D, c, hD_ne, hc_eq⟩ := clear_denominators_fin a
  have hci0 : c i0 ≠ 0 := by
    intro h0
    have h1 := hc_eq i0
    rw [h0, map_zero] at h1
    have hD_K : algebraMap (Polynomial F) K D ≠ 0 := fun hD0 =>
      hD_ne (IsFractionRing.injective (Polynomial F) K (by rw [hD0, map_zero]))
    exact mul_ne_zero hD_K ha_i0 h1.symm
  have hsum_L : ∑ i : Fin (N + 1),
      polyFracToSeriesFrac (a i) * algebraMap (FormalSeries F) L (g i) = 0 := by
    have hval := congrArg W.subtype hsum_a
    rw [map_sum, map_zero] at hval
    exact hval
  have hsum_poly : ∑ i : Fin (N + 1), polyToSeries (c i) * g i = 0 := by
    apply IsFractionRing.injective (FormalSeries F) L
    rw [map_zero, map_sum]
    have hscaled :
        polyFracToSeriesFrac (algebraMap (Polynomial F) K D) *
            (∑ i : Fin (N + 1),
              polyFracToSeriesFrac (a i) * algebraMap (FormalSeries F) L (g i)) = 0 := by
      rw [hsum_L, mul_zero]
    rw [← hscaled, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← polyFracToSeriesFrac_algebraMap, hc_eq i, map_mul, mul_assoc]
  exact ⟨c, ⟨i0, hci0⟩, hsum_poly⟩

private theorem exists_monic_aeval_zero_of_isAlgebraicSeries {F : Type u} [Field F]
    {f : FormalSeries F} (hf : IsAlgebraicSeries f) :
    let K := FractionRing (Polynomial F)
    let L := FractionRing (FormalSeries F)
    let : Algebra K L := (polyFracToSeriesFrac (F := F)).toAlgebra
    ∃ M : Polynomial K,
      M.Monic ∧ 0 < M.natDegree ∧
      Polynomial.aeval (algebraMap (FormalSeries F) L f) M = 0 := by
  rcases hf with ⟨P, hP_ne, hPf⟩
  let K := FractionRing (Polynomial F)
  let L := FractionRing (FormalSeries F)
  let : Algebra K L := (polyFracToSeriesFrac (F := F)).toAlgebra
  let PK : Polynomial K := P.map (algebraMap (Polynomial F) K)
  have hPK_ne : PK ≠ 0 := by
    intro h0
    apply hP_ne
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    have hn := congrArg (fun g => g.coeff n) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
    rw [Polynomial.coeff_zero]
    exact IsFractionRing.injective (Polynomial F) K (by rw [hn, map_zero])
  have haeval : Polynomial.aeval (algebraMap (FormalSeries F) L f) PK = 0 := by
    rw [algebraMap_series_eval P f, hPf, map_zero]
  let M : Polynomial K := PK * Polynomial.C (PK.leadingCoeff⁻¹)
  have hM_monic : M.Monic := Polynomial.monic_mul_leadingCoeff_inv hPK_ne
  have hM_aeval : Polynomial.aeval (algebraMap (FormalSeries F) L f) M = 0 := by
    dsimp only [M]
    rw [map_mul, haeval, zero_mul]
  have hd_pos : 0 < M.natDegree := by
    by_contra h0
    have hd0 : M.natDegree = 0 := by omega
    have hM1 : M = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM_monic hd0
    rw [hM1, map_one] at hM_aeval
    exact one_ne_zero hM_aeval
  exact ⟨M, hM_monic, hd_pos, hM_aeval⟩

private theorem pow_mem_span_of_monic_aeval {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    {x : L} {M : Polynomial K} (hM : M.Monic) (hd : 0 < M.natDegree)
    (hx : Polynomial.aeval x M = 0) (n : ℕ) :
    x ^ n ∈ Submodule.span K (Set.range fun j : Fin M.natDegree => x ^ j.val) := by
  let r : Polynomial K := (Polynomial.X ^ n : Polynomial K) %ₘ M
  have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial K) M
  have hxn : x ^ n = Polynomial.aeval x r := by
    have h := congrArg (Polynomial.aeval x) hdiv
    rw [map_add, map_mul, hx, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
    exact h.symm
  rw [hxn]
  have hr_deg : r.degree < M.degree := Polynomial.degree_modByMonic_lt _ hM
  have hr_sum : r = ∑ j : Fin M.natDegree, Polynomial.monomial j.val (r.coeff j.val) := by
    have hlt : r.natDegree < M.natDegree := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]
        exact hd
      · exact Polynomial.natDegree_lt_natDegree hr0 hr_deg
    conv_lhs => rw [Polynomial.as_sum_range' r M.natDegree hlt]
    exact (Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (r.coeff i)) M.natDegree).symm
  rw [hr_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, ← Algebra.smul_def]
  exact Submodule.smul_mem _ (r.coeff j.val)
    (Submodule.subset_span (s := Set.range fun j : Fin M.natDegree => x ^ j.val) ⟨j, rfl⟩)

private theorem isOreAlgebraicSeries_of_isAlgebraicSeries {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} (hf : IsAlgebraicSeries f) : IsOreAlgebraicSeries f := by
  set q := Fintype.card F
  let K := FractionRing (Polynomial F)
  let L := FractionRing (FormalSeries F)
  let : Algebra K L := (polyFracToSeriesFrac (F := F)).toAlgebra
  let : DecidableEq L := Classical.decEq L
  obtain ⟨M, hM_monic, hd_pos, hM_aeval⟩ := exists_monic_aeval_zero_of_isAlgebraicSeries hf
  let d := M.natDegree
  let x : L := algebraMap (FormalSeries F) L f
  let t : Finset L := Finset.univ.image fun j : Fin d => x ^ j.val
  have ht_card : t.card ≤ d :=
    le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])
  have hmem : ∀ i : Fin (d + 1),
      algebraMap (FormalSeries F) L (f ^ (q ^ i.val)) ∈ Submodule.span K (t : Set L) := by
    intro i
    rw [map_pow]
    have h1 := pow_mem_span_of_monic_aeval hM_monic hd_pos hM_aeval (q ^ i.val)
    have hsub : Set.range (fun j : Fin d => x ^ j.val) ⊆ (t : Set L) := by
      rintro _ ⟨j, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact Submodule.span_mono hsub h1
  obtain ⟨c, hc_ne, hsum⟩ := exists_poly_rel_of_mem_finset_span t ht_card
    (fun i : Fin (d + 1) => f ^ (q ^ i.val)) hmem
  exact ⟨d, c, hc_ne, hsum⟩

private theorem isAlgebraicSeries_of_isOreAlgebraicSeries {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} (hf : IsOreAlgebraicSeries f) : IsAlgebraicSeries f := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rcases hf with ⟨m, c, ⟨i0, hi0⟩, hsum⟩
  let P : Polynomial (Polynomial F) :=
    ∑ i : Fin (m + 1), Polynomial.monomial (q ^ i.val) (c i)
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hi0
    have hcoeff := congrArg (fun g => g.coeff (q ^ i0.val)) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single i0] at hcoeff
    · simpa only [Polynomial.coeff_monomial_apply, ↓reduceIte] using hcoeff
    · intro i _ hne
      have hpow_ne : q ^ i.val ≠ q ^ i0.val := fun heq =>
        hne (Fin.ext (Nat.pow_right_injective hq heq))
      simp only [Polynomial.coeff_monomial_apply, hpow_ne, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i0))
  refine ⟨P, hP_ne, ?_⟩
  dsimp only [evalSeriesPoly, P]
  rw [poly_eval₂_sum]
  calc ∑ i : Fin (m + 1), Polynomial.eval₂ polyToSeries f (Polynomial.monomial (q ^ i.val) (c i))
      = ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (q ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ => Polynomial.eval₂_monomial polyToSeries f
    _ = 0 := hsum

private theorem seriesQKernel_finite_of_isOreAlgebraicSeries {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} (hf : IsOreAlgebraicSeries f) :
    (seriesQKernel (Fintype.card F) f).Finite := by
  set q := Fintype.card F with hq_def
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  obtain ⟨m, c, hc0, hsum⟩ := isOreAlgebraicSeries_exists_coeff_zero_ne_zero hf
  rw [← hq_def] at hsum
  let B : ℕ := Finset.univ.sup fun i : Fin (m + 1) => (c i).natDegree
  have hc_deg : ∀ i : Fin (m + 1), (c i).natDegree ≤ B := fun i =>
    Finset.le_sup (f := fun j : Fin (m + 1) => (c j).natDegree) (Finset.mem_univ i)
  let G : FormalSeries F := polyToSeries (c 0)
  have hG_ne : G ≠ 0 := fun h0 =>
    hc0 ((polyToSeries_spec (R := F)).right.right (by rw [map_zero]; exact h0))
  let V : Set (FormalSeries F) :=
    {u | ∃ a : Fin (m + 1) → Polynomial F,
      (∀ i : Fin (m + 1), (a i).natDegree ≤ B) ∧
      G * u = ∑ i : Fin (m + 1), polyToSeries (a i) * f ^ (q ^ i.val)}
  have hfV : f ∈ V := by
    let a : Fin (m + 1) → Polynomial F := fun i => if i = 0 then c 0 else 0
    refine ⟨a, ?_, ?_⟩
    · intro i
      dsimp only [a]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact hc_deg 0
      · simp only [hi, ↓reduceIte, Polynomial.natDegree_zero, Nat.zero_le]
    · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp only [a, ↓reduceIte, Fin.val_zero, pow_zero, pow_one, G]
      · intro i _ hi
        simp only [a, hi, ↓reduceIte, map_zero, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
  have hV_fin : V.Finite := by
    let PolyB := {p : Polynomial F // p.natDegree ≤ B}
    have hPolyB_fin : Finite PolyB := by
      refine Finite.of_injective (f := fun p : PolyB => fun j : Fin (B + 1) => p.val.coeff j.val) ?_
      intro p1 p2 heq
      apply Subtype.ext
      ext n
      by_cases hn : n < B + 1
      · exact congrFun heq ⟨n, hn⟩
      · have h1 : p1.val.natDegree < n := by have := p1.property; omega
        have h2 : p2.val.natDegree < n := by have := p2.property; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1,
          Polynomial.coeff_eq_zero_of_natDegree_lt h2]
    let evalA : (Fin (m + 1) → PolyB) → FormalSeries F :=
      fun a => ∑ i : Fin (m + 1), polyToSeries (a i).val * f ^ (q ^ i.val)
    have hW_fin : (Set.range evalA).Finite := Set.finite_range evalA
    have hsub : (fun u => G * u) '' V ⊆ Set.range evalA := by
      rintro _ ⟨u, ⟨a, ha_deg, hu_eq⟩, rfl⟩
      exact ⟨fun i => ⟨a i, ha_deg i⟩, hu_eq.symm⟩
    have hinj : Function.Injective (fun u : FormalSeries F => G * u) :=
      mul_right_injective₀ hG_ne
    exact (hW_fin.subset hsub).of_finite_image (Set.injOn_of_injective hinj)
  have hV_closed : ∀ u ∈ V, ∀ r < q, cartierOp q r u ∈ V := by
    rintro u ⟨a, ha_deg, hu_eq⟩ r hr
    have hGf : G * f = - ∑ j : Fin m, polyToSeries (c j.succ) * f ^ (q ^ j.succ.val) := by
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, pow_one] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have hG2u : G * (G * u) =
        ∑ j : Fin m,
          polyToSeries (c 0 * a j.succ - a 0 * c j.succ) * f ^ (q ^ j.succ.val) := by
      rw [hu_eq, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, pow_one]
      rw [mul_add, ← mul_assoc, mul_comm G (polyToSeries (a 0)), mul_assoc, hGf,
        mul_neg, Finset.mul_sum, Finset.mul_sum, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, map_mul, map_mul, sub_mul]
      dsimp only [G]
      ring
    let P : Fin m → Polynomial F := fun j => c 0 ^ (q - 2) * (c 0 * a j.succ - a 0 * c j.succ)
    have hGqu : G ^ q * u =
        ∑ j : Fin m, polyToSeries (P j) * (f ^ (q ^ j.val)) ^ q := by
      have hq_split : G ^ q * u = G ^ (q - 2) * (G * (G * u)) := by
        have hpow : G ^ q = G ^ (q - 2) * G * G := by
          rw [mul_assoc, ← sq, ← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
      rw [hq_split, hG2u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpowf : f ^ (q ^ j.succ.val) = (f ^ (q ^ j.val)) ^ q := by
        rw [Fin.val_succ, pow_succ, pow_mul]
      dsimp only [P, G]
      rw [hpowf, map_mul, map_pow, mul_assoc]
    have hP_deg : ∀ j : Fin m, (P j).natDegree ≤ q * B := by
      intro j
      have hmul_deg : ∀ p1 p2 : Polynomial F, p1.natDegree ≤ B → p2.natDegree ≤ B →
          (p1 * p2).natDegree ≤ 2 * B := fun p1 p2 hp1 hp2 => by
        calc (p1 * p2).natDegree ≤ p1.natDegree + p2.natDegree := Polynomial.natDegree_mul_le
          _ ≤ B + B := add_le_add hp1 hp2
          _ = 2 * B := by omega
      have hsub : (c 0 * a j.succ - a 0 * c j.succ).natDegree ≤ 2 * B :=
        le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (hmul_deg _ _ (hc_deg 0) (ha_deg j.succ))
            (hmul_deg _ _ (ha_deg 0) (hc_deg j.succ)))
      have hpow : (c 0 ^ (q - 2)).natDegree ≤ (q - 2) * B :=
        le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (q - 2) (hc_deg 0))
      calc (P j).natDegree
          ≤ (c 0 ^ (q - 2)).natDegree + (c 0 * a j.succ - a 0 * c j.succ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (q - 2) * B + 2 * B := add_le_add hpow hsub
        _ = q * B := by
            rw [← add_mul]
            congr 1
            omega
    let a' : Fin (m + 1) → Polynomial F :=
      fun i => if h : i.val < m then cartierPoly q r (P ⟨i.val, h⟩) else 0
    refine ⟨a', ?_, ?_⟩
    · intro i
      dsimp only [a']
      split_ifs with hi
      · exact natDegree_cartierPoly_le hq1 r B (P ⟨i.val, hi⟩) (hP_deg ⟨i.val, hi⟩)
      · rw [Polynomial.natDegree_zero]
        exact Nat.zero_le B
    · have hsemilin := (cartierOp_section_semilinear_and_iter (F := F)).right.right.left
      rw [← hq_def] at hsemilin
      have happ := congrArg (cartierOp q r) hGqu
      rw [hsemilin r hr G u, cartierOp_sum] at happ
      rw [happ, Fin.sum_univ_castSucc]
      have hlast : a' (Fin.last m) = 0 := by
        dsimp only [a']
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      rw [hlast, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (polyToSeries (P j)), hsemilin r hr,
        ← polyToSeries_cartierPoly hq1 r (P j), mul_comm]
      have hcast : a' j.castSucc = cartierPoly q r (P j) := by
        dsimp only [a']
        simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
      rw [hcast, Fin.val_castSucc]
  have hiter_mem : ∀ (k r : ℕ), r < q ^ k → cartierIter q k r f ∈ V := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by simp only [pow_zero] at hr; omega
      subst hr0
      have hfeq : cartierIter q 0 0 f = f := by
        ext n
        simp only [cartierIter, pow_zero, one_mul, add_zero]
      rw [hfeq]
      exact hfV
    | succ k ih =>
      intro r hr
      have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
      have hrem : r % q ^ k < q ^ k := Nat.mod_lt r hqk_pos
      have hdiv : r / q ^ k < q := by
        rw [Nat.div_lt_iff_lt_mul hqk_pos, ← pow_succ']
        exact hr
      have hcomp := (cartierOp_section_semilinear_and_iter (F := F)).right.right.right
        k (r % q ^ k) (r / q ^ k) f
      rw [Nat.div_add_mod] at hcomp
      rw [← hcomp]
      exact hV_closed _ (ih (r % q ^ k) hrem) (r / q ^ k) hdiv
  have hsub_kern : seriesQKernel q f ⊆ FormalSeries.coeff '' V := by
    rintro g ⟨k, r, hr, rfl⟩
    exact ⟨cartierIter q k r f, hiter_mem k r hr, rfl⟩
  exact (hV_fin.image FormalSeries.coeff).subset hsub_kern

private theorem series_pow_card_pow_add {F : Type u} [Field F] [Fintype F]
    (u v : FormalSeries F) (t : ℕ) :
    (u + v) ^ (Fintype.card F ^ t) = u ^ (Fintype.card F ^ t) + v ^ (Fintype.card F ^ t) := by
  rw [formalSeries_pow_card_pow_eq_dilate, formalSeries_pow_card_pow_eq_dilate,
    formalSeries_pow_card_pow_eq_dilate]
  ext n
  dsimp only [seriesDilate]
  rw [formalSeries_coeff_add, formalSeries_coeff_add]
  by_cases hd : Fintype.card F ^ t ∣ n
  · simp only [hd, ↓reduceIte]
  · simp only [hd, ↓reduceIte, add_zero]

private theorem series_pow_card_pow_sum {F : Type u} [Field F] [Fintype F]
    {ι : Type*} (s : Finset ι) (u : ι → FormalSeries F) (t : ℕ) :
    (∑ i ∈ s, u i) ^ (Fintype.card F ^ t) = ∑ i ∈ s, (u i) ^ (Fintype.card F ^ t) := by
  let : DecidableEq ι := Classical.decEq ι
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqt : Fintype.card F ^ t ≠ 0 := pow_ne_zero t (by omega)
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, zero_pow hqt]
  · intro a s' ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, series_pow_card_pow_add, ih]

private theorem exists_finset_cartier_closed_of_seriesQKernel_finite {R : Type u}
    {q : ℕ} (hq : 2 ≤ q) {f : FormalSeries R} (hfin : (seriesQKernel q f).Finite) :
    ∃ S : Finset (FormalSeries R),
      f ∈ S ∧ ∀ g ∈ S, ∀ r < q, cartierOp q r g ∈ S := by
  have hq_pos : 0 < q := by omega
  let K0 : Set (FormalSeries R) := {g | g.coeff ∈ seriesQKernel q f}
  have hK0_fin : K0.Finite :=
    hfin.preimage (Set.injOn_of_injective (fun _ _ h => FormalSeries.ext h))
  refine ⟨hK0_fin.toFinset, ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨0, 0, by simp only [pow_zero]; omega,
      by ext n; simp only [pow_zero, one_mul, add_zero]⟩
  · intro g hg r hr
    rw [Set.Finite.mem_toFinset] at hg ⊢
    rcases hg with ⟨k, r0, hr0, hg_eq⟩
    refine ⟨k + 1, q ^ k * r + r0, ?_, ?_⟩
    · have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
      rw [pow_succ]
      nlinarith
    · ext n
      have h1 := congrFun hg_eq (q * n + r)
      change g.coeff (q * n + r) = _
      rw [h1]
      congr 1
      ring

private theorem isOreAlgebraicSeries_of_seriesQKernel_finite {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} (hfin : (seriesQKernel (Fintype.card F) f).Finite) :
    IsOreAlgebraicSeries f := by
  set q := Fintype.card F with hq_def
  obtain ⟨S, hfS, hS_closed⟩ :=
    exists_finset_cartier_closed_of_seriesQKernel_finite (Fintype.one_lt_card (α := F)) hfin
  let s : ℕ := S.card
  let K := FractionRing (Polynomial F)
  let L := FractionRing (FormalSeries F)
  let : Algebra K L := (polyFracToSeriesFrac (F := F)).toAlgebra
  let : DecidableEq L := Classical.decEq L
  let t : Finset L := S.image fun h : FormalSeries F =>
    algebraMap (FormalSeries F) L (h ^ (q ^ s))
  let W : Submodule K L := Submodule.span K (t : Set L)
  have hgen_mem : ∀ j ≤ s, ∀ g ∈ S,
      algebraMap (FormalSeries F) L (g ^ (q ^ (s - j))) ∈ W := by
    intro j
    induction j with
    | zero =>
      intro _ g hg
      rw [Nat.sub_zero]
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
    | succ j ih =>
      intro hj g hg
      let u := s - (j + 1)
      have hu1 : u + 1 = s - j := by omega
      have hsec := (cartierOp_section_semilinear_and_iter (F := F)).left g
      rw [← hq_def] at hsec
      have hpow : g ^ (q ^ u) =
          ∑ r ∈ Finset.range q,
            polyToSeries (Polynomial.X ^ (r * q ^ u)) * (cartierOp q r g) ^ (q ^ (u + 1)) := by
        conv_lhs => rw [hsec]
        rw [hq_def, series_pow_card_pow_sum, ← hq_def]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ', map_pow,
          (polyToSeries_spec (R := F)).right.left]
      rw [show s - (j + 1) = u from rfl, hpow, map_sum]
      refine Submodule.sum_mem W fun r hr => ?_
      have hr_lt : r < q := Finset.mem_range.mp hr
      rw [map_mul, ← polyFracToSeriesFrac_algebraMap]
      change (algebraMap (Polynomial F) K (Polynomial.X ^ (r * q ^ u))) •
          algebraMap (FormalSeries F) L ((cartierOp q r g) ^ (q ^ (u + 1))) ∈ W
      rw [hu1]
      exact Submodule.smul_mem W _ (ih (by omega) (cartierOp q r g) (hS_closed g hg r hr_lt))
  have hf_mem : ∀ i : Fin (s + 1),
      algebraMap (FormalSeries F) L (f ^ (q ^ i.val)) ∈ W := by
    intro i
    have hi : i.val ≤ s := Nat.lt_succ_iff.mp i.isLt
    have hsub : s - (s - i.val) = i.val := by omega
    rw [← hsub]
    exact hgen_mem (s - i.val) (Nat.sub_le s i.val) f hfS
  have ht_card : t.card ≤ s := Finset.card_image_le
  obtain ⟨c, hc_ne, hsum⟩ := exists_poly_rel_of_mem_finset_span t ht_card
    (fun i : Fin (s + 1) => f ^ (q ^ i.val)) hf_mem
  exact ⟨s, c, hc_ne, hsum⟩

private theorem evalDigitsBase_natDigitsLSD (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    evalDigitsBase q (natDigitsLSD q hq n) = n := by
  have h := (natDigitsLSD_spec q hq).right.right n
  dsimp only at h
  rw [sum_digits_eq_evalDigitsBase] at h
  exact h

private def natDigitsFixed (q : ℕ) (hq : 2 ≤ q) : ℕ → ℕ → List (Fin q)
  | 0, _ => []
  | k + 1, r =>
    ⟨r % q, Nat.mod_lt r (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ ::
      natDigitsFixed q hq k (r / q)

private theorem natDigitsFixed_eq_append_zeros (q : ℕ) (hq : 2 ≤ q) (k r : ℕ) (hr : r < q ^ k) :
    ∃ t : ℕ,
      natDigitsFixed q hq k r =
        natDigitsLSD q hq r ++ List.replicate t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩ := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp only [pow_zero] at hr; omega
    subst hr0
    exact ⟨0, by rw [(natDigitsLSD_spec q hq).left]; rfl⟩
  | succ k ih =>
    have hq_pos : 0 < q := by omega
    have hr_div : r / q < q ^ k := by
      rw [Nat.div_lt_iff_lt_mul hq_pos, ← pow_succ]
      exact hr
    by_cases hr0 : r = 0
    · subst hr0
      obtain ⟨t, ht⟩ := ih 0 (pow_pos hq_pos k)
      refine ⟨t + 1, ?_⟩
      dsimp only [natDigitsFixed]
      rw [Nat.zero_div, ht, (natDigitsLSD_spec q hq).left, List.nil_append, List.nil_append]
      have h0mod : (⟨0 % q, Nat.mod_lt 0 (Nat.lt_of_lt_of_le Nat.zero_lt_two hq)⟩ : Fin q) =
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩ := Fin.ext (Nat.zero_mod q)
      rw [h0mod, List.replicate_succ]
    · obtain ⟨t, ht⟩ := ih (r / q) hr_div
      refine ⟨t, ?_⟩
      dsimp only [natDigitsFixed]
      rw [(natDigitsLSD_spec q hq).right.left r (by omega), List.cons_append, ht]

private theorem natDigitsFixed_append_natDigitsLSD (q : ℕ) (hq : 2 ≤ q) (k r n : ℕ)
    (hr : r < q ^ k) :
    ∃ t : ℕ,
      natDigitsFixed q hq k r ++ natDigitsLSD q hq n =
        natDigitsLSD q hq (q ^ k * n + r) ++
          List.replicate t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hq⟩ := by
  by_cases hn : n = 0
  · subst hn
    rw [(natDigitsLSD_spec q hq).left, List.append_nil, mul_zero, zero_add]
    exact natDigitsFixed_eq_append_zeros q hq k r hr
  · refine ⟨0, ?_⟩
    rw [List.replicate_zero, List.append_nil]
    have hq_pos : 0 < q := by omega
    induction k generalizing r with
    | zero =>
      have hr0 : r = 0 := by simp only [pow_zero] at hr; omega
      subst hr0
      simp only [natDigitsFixed, List.nil_append, pow_zero, one_mul, add_zero]
    | succ k ih =>
      have hr_div : r / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul hq_pos, ← pow_succ]
        exact hr
      have hpos : 1 ≤ q ^ (k + 1) * n + r := by
        have h1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq_pos
        have h2 : 1 ≤ n := by omega
        nlinarith
      have hmod : (q ^ (k + 1) * n + r) % q = r % q := by
        rw [pow_succ', mul_assoc, Nat.mul_add_mod]
      have hdiv : (q ^ (k + 1) * n + r) / q = q ^ k * n + r / q := by
        rw [pow_succ', mul_assoc, Nat.mul_add_div hq_pos]
      dsimp only [natDigitsFixed]
      rw [(natDigitsLSD_spec q hq).right.left _ hpos, List.cons_append, ih (r / q) hr_div, hdiv]
      congr 1
      exact Fin.ext hmod.symm

private theorem seriesQKernel_finite_iff_isQAutomatic {R : Type u} (q : ℕ) (hq : 2 ≤ q)
    (f : FormalSeries R) :
    (seriesQKernel q f).Finite ↔ IsQAutomatic q hq f.coeff := by
  constructor
  · intro hfin
    obtain ⟨S, hfS, hS_closed⟩ := exists_finset_cartier_closed_of_seriesQKernel_finite hq hfin
    let s : ℕ := S.card
    let e : {g // g ∈ S} ≃ Fin s := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let A : FiniteLSDAutomaton q hq R (Fin s) :=
      { start := e ⟨f, hfS⟩
        step := fun i d => e ⟨cartierOp q d.val (e.symm i).val,
          hS_closed (e.symm i).val (e.symm i).property d.val d.isLt⟩
        out := fun i => (e.symm i).val.coeff 0
        zero_out := fun i => by
          simp only [Equiv.symm_apply_apply, cartierOp, mul_zero, add_zero] }
    have hfold : ∀ (ds : List (Fin q)) (st : {g // g ∈ S}),
        (e.symm (ds.foldl A.step (e st))).val =
          cartierIter q ds.length (evalDigitsBase q ds) st.val := by
      intro ds
      induction ds with
      | nil =>
        intro st
        ext n
        simp only [List.foldl_nil, Equiv.symm_apply_apply, List.length_nil, pow_zero, one_mul,
          evalDigitsBase, add_zero, cartierIter]
      | cons d ds ih =>
        intro st
        have hstep : A.step (e st) d =
            e ⟨cartierOp q d.val st.val, hS_closed st.val st.property d.val d.isLt⟩ := by
          dsimp only [A]
          simp only [Equiv.symm_apply_apply]
        rw [List.foldl_cons, hstep, ih ⟨cartierOp q d.val st.val, _⟩]
        ext n
        simp only [cartierIter, cartierOp, List.length_cons, evalDigitsBase]
        congr 1
        ring
    refine ⟨Fin s, inferInstance, A, fun n => ?_⟩
    dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits, A]
    have hf_eval := hfold (natDigitsLSD q hq n) ⟨f, hfS⟩
    have h0 := congrArg (fun g : FormalSeries R => g.coeff 0) hf_eval
    rw [h0]
    simp only [cartierIter, mul_zero, zero_add, evalDigitsBase_natDigitsLSD]
  · rintro ⟨S, hFinS, A, hA⟩
    let phi : S → (ℕ → R) := fun s n => A.out ((natDigitsLSD q hq n).foldl A.step s)
    have hsub : seriesQKernel q f ⊆ Set.range phi := by
      rintro g ⟨k, r, hr, rfl⟩
      refine ⟨(natDigitsFixed q hq k r).foldl A.step A.start, ?_⟩
      ext n
      dsimp only [phi]
      obtain ⟨t, ht⟩ := natDigitsFixed_append_natDigitsLSD q hq k r n hr
      have heval := congrArg A.evalDigits ht
      rw [A.evalDigits_append_zeros] at heval
      rw [← hA (q ^ k * n + r)]
      change A.out ((natDigitsLSD q hq n).foldl A.step
        ((natDigitsFixed q hq k r).foldl A.step A.start)) =
          A.evalDigits (natDigitsLSD q hq (q ^ k * n + r))
      rw [← List.foldl_append]
      exact heval
    exact (Set.finite_range phi).subset hsub

/-- G. Christol (1979) and G. Christol, T. Kamae, M. Mendès France, & G. Rauzy's (1980) complete
four-way finite-field algebraicity theorem: for every finite field `F` (`q = Fintype.card F`) and
every formal power series `f : FormalSeries F`, the following are pairwise equivalent:
(1) `f` is algebraic over `F[X]`;
(2) `f` satisfies a nontrivial Ore `q`-linearized relation over `F[X]`;
(3) the `q`-kernel `seriesQKernel q f` is finite;
(4) `f.coeff` is `q`-automatic (computed by a finite LSD `q`-DFAO). -/
theorem christol_four_way_algebraic_iff {F : Type u} [Field F] [Fintype F]
    (f : FormalSeries F) :
    let q := Fintype.card F
    let hq : 2 ≤ q := Fintype.one_lt_card
    (IsAlgebraicSeries f ↔ IsOreAlgebraicSeries f) ∧
    (IsOreAlgebraicSeries f ↔ (seriesQKernel q f).Finite) ∧
    ((seriesQKernel q f).Finite ↔ IsQAutomatic q hq f.coeff) ∧
    (IsAlgebraicSeries f ↔ IsQAutomatic q hq f.coeff) := by
  dsimp only
  have h12 : IsAlgebraicSeries f ↔ IsOreAlgebraicSeries f :=
    ⟨isOreAlgebraicSeries_of_isAlgebraicSeries, isAlgebraicSeries_of_isOreAlgebraicSeries⟩
  have h23 : IsOreAlgebraicSeries f ↔ (seriesQKernel (Fintype.card F) f).Finite :=
    ⟨seriesQKernel_finite_of_isOreAlgebraicSeries, isOreAlgebraicSeries_of_seriesQKernel_finite⟩
  have h34 : (seriesQKernel (Fintype.card F) f).Finite ↔
      IsQAutomatic (Fintype.card F) Fintype.one_lt_card f.coeff :=
    seriesQKernel_finite_iff_isQAutomatic (Fintype.card F) Fintype.one_lt_card f
  exact ⟨h12, h23, h34, h12.trans (h23.trans h34)⟩


/-! ### 3. Furstenberg (1967) Hadamard product, rationality, and automatic vs. transcendental -/

/-- Hadamard (coefficientwise) product `(f ⊙ g)_n = f_n * g_n` of two formal power series. -/
@[expose] def hadamardMul {R : Type u} [Mul R] (f g : FormalSeries R) : FormalSeries R :=
  ⟨fun n => f.coeff n * g.coeff n⟩

/-- H. Furstenberg's (1967) finite-field Hadamard-product closure (a corollary of Theorem 2, proved
here via Christol's automaton product) together with closure under arbitrary binary coefficientwise
combiners `φ : F → F → F`: if `f, g : FormalSeries F` are algebraic over `F[X]`, then both
`hadamardMul f g` and `⟨fun n => φ (f.coeff n) (g.coeff n)⟩` are algebraic over `F[X]`. -/
theorem furstenberg_hadamard_and_pointwise_algebraic {F : Type u} [Field F] [Finite F]
    {f g : FormalSeries F} (hf : IsAlgebraicSeries f) (hg : IsAlgebraicSeries g) :
    IsAlgebraicSeries (hadamardMul f g) ∧
    (∀ φ : F → F → F, IsAlgebraicSeries ⟨fun n => φ (f.coeff n) (g.coeff n)⟩) := by
  let : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpw : ∀ φ : F → F → F, IsAlgebraicSeries ⟨fun n => φ (f.coeff n) (g.coeff n)⟩ := by
    intro φ
    obtain ⟨S1, hFin1, A1, hA1⟩ :=
      (christol_four_way_algebraic_iff f).right.right.right.mp hf
    obtain ⟨S2, hFin2, A2, hA2⟩ :=
      (christol_four_way_algebraic_iff g).right.right.right.mp hg
    let A : FiniteLSDAutomaton q hq F (S1 × S2) :=
      { start := (A1.start, A2.start)
        step := fun p d => (A1.step p.fst d, A2.step p.snd d)
        out := fun p => φ (A1.out p.fst) (A2.out p.snd)
        zero_out := fun p => by
          dsimp only
          rw [A1.zero_out, A2.zero_out] }
    have hfold : ∀ (ds : List (Fin q)) (s1 : S1) (s2 : S2),
        ds.foldl A.step (s1, s2) = (ds.foldl A1.step s1, ds.foldl A2.step s2) := by
      intro ds
      induction ds with
      | nil => intro _ _; rfl
      | cons d ds ih =>
        intro s1 s2
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        exact ih (A1.step s1 d) (A2.step s2 d)
    have hauto : IsQAutomatic q hq (fun n => φ (f.coeff n) (g.coeff n)) := by
      refine ⟨S1 × S2, inferInstance, A, fun n => ?_⟩
      dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits, A]
      rw [hfold, ← hA1 n, ← hA2 n]
      rfl
    exact (christol_four_way_algebraic_iff
      ⟨fun n => φ (f.coeff n) (g.coeff n)⟩).right.right.right.mpr hauto
  exact ⟨hpw (fun a b => a * b), hpw⟩

/-- Unary Cartier section closure of finite-field algebraic power series: if `f : FormalSeries F`
is algebraic over `F[X]`, then `cartierOp q r f` is algebraic over `F[X]` for every `r < q`
(`q = Fintype.card F`). -/
theorem isAlgebraicSeries_cartierOp {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} (hf : IsAlgebraicSeries f) (r : ℕ) (hr : r < Fintype.card F) :
    IsAlgebraicSeries (cartierOp (Fintype.card F) r f) := by
  set q := Fintype.card F
  have hf_fin : (seriesQKernel q f).Finite :=
    ((christol_four_way_algebraic_iff f).left.trans
      (christol_four_way_algebraic_iff f).right.left).mp hf
  have hsub : seriesQKernel q (cartierOp q r f) ⊆ seriesQKernel q f := by
    rintro h ⟨k, s, hs, rfl⟩
    refine ⟨k + 1, q * s + r, ?_, ?_⟩
    · rw [pow_succ']
      nlinarith
    · ext n
      dsimp only [cartierOp]
      congr 1
      ring
  have hc_fin : (seriesQKernel q (cartierOp q r f)).Finite := hf_fin.subset hsub
  exact ((christol_four_way_algebraic_iff (cartierOp q r f)).left.trans
    (christol_four_way_algebraic_iff (cartierOp q r f)).right.left).mpr hc_fin

/-- Ring closure of algebraic power series over any field `F` (`0`, `1`, `+`, `-`, `*`, and all
polynomials `polyToSeries p`). -/
theorem isAlgebraicSeries_ring_closure {F : Type u} [Field F] :
    (∀ p : Polynomial F, IsAlgebraicSeries (polyToSeries p)) ∧
    (∀ f g : FormalSeries F, IsAlgebraicSeries f → IsAlgebraicSeries g →
      IsAlgebraicSeries (f + g) ∧ IsAlgebraicSeries (-f) ∧ IsAlgebraicSeries (f * g)) := by
  refine ⟨?_, ?_⟩
  · intro p
    let P : Polynomial (Polynomial F) := Polynomial.X - Polynomial.C p
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
        sub_zero, Polynomial.coeff_zero] at h1
      exact one_ne_zero h1
    refine ⟨P, hP_ne, ?_⟩
    dsimp only [evalSeriesPoly, P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]
  · intro f g hf hg
    let K := FractionRing (Polynomial F)
    let L := FractionRing (FormalSeries F)
    let : Algebra K L := (polyFracToSeriesFrac (F := F)).toAlgebra
    let : DecidableEq L := Classical.decEq L
    obtain ⟨Mf, hMf_monic, hdf_pos, hMf_aeval⟩ := exists_monic_aeval_zero_of_isAlgebraicSeries hf
    obtain ⟨Mg, hMg_monic, hdg_pos, hMg_aeval⟩ := exists_monic_aeval_zero_of_isAlgebraicSeries hg
    let x : L := algebraMap (FormalSeries F) L f
    let y : L := algebraMap (FormalSeries F) L g
    let df := Mf.natDegree
    let dg := Mg.natDegree
    let gen : Fin df × Fin dg → L := fun p => x ^ p.fst.val * y ^ p.snd.val
    let t : Finset L := Finset.univ.image gen
    let W : Submodule K L := Submodule.span K (t : Set L)
    have hxy_mem : ∀ m n : ℕ, x ^ m * y ^ n ∈ W := by
      intro m n
      have hx_mem := pow_mem_span_of_monic_aeval hMf_monic hdf_pos hMf_aeval m
      have hy_mem := pow_mem_span_of_monic_aeval hMg_monic hdg_pos hMg_aeval n
      refine Submodule.span_induction (p := fun u _ => ∀ v ∈ Submodule.span K
          (Set.range fun j : Fin dg => y ^ j.val), u * v ∈ W) ?_ ?_ ?_ ?_ hx_mem (y ^ n) hy_mem
      · rintro _ ⟨a, rfl⟩ v hv
        refine Submodule.span_induction (p := fun v _ => x ^ a.val * v ∈ W) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨b, rfl⟩
          exact Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen (Finset.mem_univ (a, b))))
        · rw [mul_zero]; exact W.zero_mem
        · intro u1 u2 _ _ h1 h2; rw [mul_add]; exact W.add_mem h1 h2
        · intro c u _ hu; rw [mul_smul_comm]; exact W.smul_mem c hu
      · intro v _; rw [zero_mul]; exact W.zero_mem
      · intro u1 u2 _ _ h1 h2 v hv; rw [add_mul]; exact W.add_mem (h1 v hv) (h2 v hv)
      · intro c u _ hu v hv; rw [smul_mul_assoc]; exact W.smul_mem c (hu v hv)
    let N := df * dg
    have ht_card : t.card ≤ N :=
      le_trans Finset.card_image_le
        (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    have halg_of_pows : ∀ h : FormalSeries F,
        (∀ n : ℕ, algebraMap (FormalSeries F) L (h ^ n) ∈ W) → IsAlgebraicSeries h := by
      intro h hh
      obtain ⟨c, ⟨i0, hci0⟩, hsum_poly⟩ := exists_poly_rel_of_mem_finset_span t ht_card
        (fun i : Fin (N + 1) => h ^ i.val) (fun i => hh i.val)
      let P : Polynomial (Polynomial F) := ∑ i : Fin (N + 1), Polynomial.monomial i.val (c i)
      have hP_ne : P ≠ 0 := by
        intro h0
        apply hci0
        have hcoeff := congrArg (fun q => q.coeff i0.val) h0
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single i0] at hcoeff
        · simpa only [Polynomial.coeff_monomial_apply, ↓reduceIte] using hcoeff
        · intro i _ hne
          have hne_val : i.val ≠ i0.val := fun heq => hne (Fin.ext heq)
          simp only [Polynomial.coeff_monomial_apply, hne_val, ↓reduceIte]
        · intro hmem'
          exact False.elim (hmem' (Finset.mem_univ i0))
      refine ⟨P, hP_ne, ?_⟩
      dsimp only [evalSeriesPoly, P]
      rw [poly_eval₂_sum]
      calc ∑ i : Fin (N + 1),
              Polynomial.eval₂ polyToSeries h (Polynomial.monomial i.val (c i))
          = ∑ i : Fin (N + 1), polyToSeries (c i) * h ^ i.val := by
            refine Finset.sum_congr rfl fun i _ => Polynomial.eval₂_monomial polyToSeries h
        _ = 0 := hsum_poly
    refine ⟨halg_of_pows (f + g) ?_, halg_of_pows (-f) ?_, halg_of_pows (f * g) ?_⟩
    · intro n
      rw [map_pow, map_add, add_pow]
      refine Submodule.sum_mem W fun m _ => ?_
      have hsmul : x ^ m * y ^ (n - m) * (n.choose m : L) =
          (n.choose m : K) • (x ^ m * y ^ (n - m)) := by
        rw [Algebra.smul_def, map_natCast, mul_comm]
      rw [hsmul]
      exact W.smul_mem (n.choose m : K) (hxy_mem m (n - m))
    · intro n
      rw [map_pow, map_neg, neg_eq_neg_one_mul, mul_pow]
      have hsmul : (-1 : L) ^ n * x ^ n = ((-1 : K) ^ n) • (x ^ n * y ^ 0) := by
        rw [pow_zero, mul_one, Algebra.smul_def, map_pow, map_neg, map_one]
      rw [hsmul]
      exact W.smul_mem ((-1 : K) ^ n) (hxy_mem n 0)
    · intro n
      rw [map_pow, map_mul, mul_pow]
      exact hxy_mem n n

/-- `f ∈ R[[X]]` is rational over `R[X]` if `B(X) * f(X) = A(X)` for some `A, B ∈ R[X]`, `B ≠ 0`. -/
@[expose] def IsRationalSeries {R : Type u} [CommRing R] (f : FormalSeries R) : Prop :=
  ∃ A B : Polynomial R, B ≠ 0 ∧ polyToSeries B * f = polyToSeries A

/-- Eventual periodicity of a sequence `a : ℕ → α` (`∀ n ≥ N, a (n + p) = a n` with `p ≥ 1`). -/
@[expose] def IsEventuallyPeriodicSeq {α : Type u} (a : ℕ → α) : Prop :=
  ∃ N p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n

private theorem exists_poly_shift_X_pow {R : Type u} [CommRing R] (P : Polynomial R) (t : ℕ)
    (hlow : ∀ n < t, P.coeff n = 0) :
    ∃ P0 : Polynomial R,
      (∀ i : ℕ, P0.coeff i = P.coeff (i + t)) ∧ Polynomial.X ^ t * P0 = P := by
  let P0 : Polynomial R :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (P.coeff (i + t))
  have hP0_coeff : ∀ i : ℕ, P0.coeff i = P.coeff (i + t) := by
    intro i
    dsimp only [P0]
    rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ P.natDegree
    · rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
      · intro m _ hm
        simp only [Polynomial.coeff_monomial_apply, hm, ↓reduceIte]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    · have hlt : P.natDegree < i + t := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hml : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hne : m ≠ i := by omega
      simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]
  refine ⟨P0, hP0_coeff, ?_⟩
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hn : t ≤ n
  · simp only [hn, ↓reduceIte, hP0_coeff, Nat.sub_add_cancel hn]
  · simp only [hn, ↓reduceIte]
    exact (hlow n (by omega)).symm

/-- Over every finite field `F`, a formal power series is rational over `F[X]` iff its coefficient
sequence is eventually periodic, and every rational series is algebraic over `F[X]`. -/
theorem isRationalSeries_iff_eventuallyPeriodic {F : Type u} [Field F] [Finite F]
    (f : FormalSeries F) :
    (IsRationalSeries f ↔ IsEventuallyPeriodicSeq f.coeff) ∧
    (IsRationalSeries f → IsAlgebraicSeries f) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨A, B, hB_ne, hBA⟩
    let : DecidablePred fun n : ℕ => B.coeff n ≠ 0 := Classical.decPred _
    have hB_ex : ∃ n : ℕ, B.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hB_ne (AddMonoidAlgebra.ext (Finsupp.ext fun n => hall n))
    let t := Nat.find hB_ex
    have ht_spec : B.coeff t ≠ 0 := Nat.find_spec hB_ex
    have ht_min : ∀ n < t, B.coeff n = 0 := by
      intro n hn
      by_contra hne
      exact Nat.find_min hB_ex hn hne
    obtain ⟨B0, hB0_coeff, hB_fac⟩ := exists_poly_shift_X_pow B t ht_min
    have hA_low : ∀ n < t, A.coeff n = 0 := by
      intro n hn
      have h1 := congrArg (fun s => s.coeff n) hBA
      rw [← hB_fac, map_mul, map_pow, (polyToSeries_spec (R := F)).right.left, mul_assoc,
        coeff_seriesX_pow_mul] at h1
      have hnot : ¬ t ≤ n := by omega
      simp only [hnot, ↓reduceIte] at h1
      exact h1.symm
    obtain ⟨A0, _, hA_fac⟩ := exists_poly_shift_X_pow A t hA_low
    have hXt_ne : (seriesX (R := F)) ^ t ≠ 0 := by
      intro h0
      have h1 := congrArg (fun s => s.coeff t) h0
      rw [coeff_seriesX_pow, formalSeries_coeff_zero] at h1
      simp only [↓reduceIte] at h1
      exact one_ne_zero h1
    have hB0A0 : polyToSeries B0 * f = polyToSeries A0 := by
      apply mul_left_cancel₀ hXt_ne
      rw [← mul_assoc, ← (polyToSeries_spec (R := F)).right.left, ← map_pow, ← map_mul,
        ← map_mul, hB_fac, hA_fac]
      exact hBA
    have hB0_zero : B0.coeff 0 ≠ 0 := by
      rw [hB0_coeff, zero_add]
      exact ht_spec
    let d := B0.natDegree
    let M := max (A0.natDegree + 1) d
    have hrec : ∀ n : ℕ, M ≤ n →
        f.coeff n =
          -(B0.coeff 0)⁻¹ *
            ∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (n - (j.val + 1)) := by
      intro n hn
      have hnA : A0.natDegree < n := by omega
      have hnd : d ≤ n := by omega
      have h0 : (polyToSeries B0 * f).coeff n = 0 := by
        rw [hB0A0]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hnA
      rw [formalSeries_coeff_mul] at h0
      change ∑ i ∈ Finset.range (n + 1), B0.coeff i * f.coeff (n - i) = 0 at h0
      have htrunc :
          ∑ i ∈ Finset.range (n + 1), B0.coeff i * f.coeff (n - i) =
            ∑ i ∈ Finset.range (d + 1), B0.coeff i * f.coeff (n - i) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
        have hgt : d < i := by
          have := Finset.mem_range.not.mp hi
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [htrunc, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at h0
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at h0
      have hlin : B0.coeff 0 * f.coeff n =
          -∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (n - (j.val + 1)) :=
        eq_neg_of_add_eq_zero_left h0
      calc f.coeff n = (B0.coeff 0)⁻¹ * (B0.coeff 0 * f.coeff n) := by
            rw [← mul_assoc, inv_mul_cancel₀ hB0_zero, one_mul]
        _ = -(B0.coeff 0)⁻¹ * ∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (n - (j.val + 1)) := by
            rw [hlin, mul_neg, neg_mul]
    by_cases hd0 : d = 0
    · refine ⟨M, 1, le_refl 1, fun n hn => ?_⟩
      have h1 := hrec n hn
      have h2 := hrec (n + 1) (by omega)
      have hsum0 : ∀ m : ℕ, ∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (m - (j.val + 1)) = 0 := by
        intro m
        refine Finset.sum_eq_zero fun j _ => ?_
        have := j.isLt
        omega
      rw [hsum0 n, mul_zero] at h1
      rw [hsum0 (n + 1), mul_zero] at h2
      rw [h1, h2]
    · have hd_pos : 0 < d := by omega
      let win : ℕ → (Fin d → F) := fun k j => f.coeff (M + k + j.val)
      have hwin_step : ∀ k1 k2 : ℕ, win k1 = win k2 → win (k1 + 1) = win (k2 + 1) := by
        intro k1 k2 heq
        funext j
        dsimp only [win]
        by_cases hj : j.val + 1 < d
        · have h1 := congrFun heq ⟨j.val + 1, hj⟩
          dsimp only [win] at h1
          have ha1 : M + (k1 + 1) + j.val = M + k1 + (j.val + 1) := by omega
          have ha2 : M + (k2 + 1) + j.val = M + k2 + (j.val + 1) := by omega
          rw [ha1, ha2, h1]
        · have hj_eq : j.val + 1 = d := by have := j.isLt; omega
          have ha1 : M + (k1 + 1) + j.val = M + k1 + d := by omega
          have ha2 : M + (k2 + 1) + j.val = M + k2 + d := by omega
          rw [ha1, ha2, hrec (M + k1 + d) (by omega), hrec (M + k2 + d) (by omega)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hi_lt : d - (i.val + 1) < d := by omega
          have h1 := congrFun heq ⟨d - (i.val + 1), hi_lt⟩
          dsimp only [win] at h1
          have hs1 : M + k1 + d - (i.val + 1) = M + k1 + (d - (i.val + 1)) := by omega
          have hs2 : M + k2 + d - (i.val + 1) = M + k2 + (d - (i.val + 1)) := by omega
          rw [hs1, hs2, h1]
      obtain ⟨k1, k2, hne, hweq⟩ := Finite.exists_ne_map_eq_of_infinite win
      have hpair : ∃ a b : ℕ, a < b ∧ win a = win b := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨k1, k2, hlt, hweq⟩
        · exact ⟨k2, k1, hgt, hweq.symm⟩
      rcases hpair with ⟨a, b, hab, hwa⟩
      let p := b - a
      have hp : 1 ≤ p := by omega
      have hwin_per : ∀ r : ℕ, win (a + r + p) = win (a + r) := by
        intro r
        induction r with
        | zero =>
          have hab' : a + 0 + p = b := by omega
          rw [hab', add_zero, hwa]
        | succ r ih =>
          have h1 : a + (r + 1) + p = (a + r + p) + 1 := by omega
          have h2 : a + (r + 1) = (a + r) + 1 := by omega
          rw [h1, h2]
          exact hwin_step _ _ ih
      refine ⟨M + a, p, hp, fun n hn => ?_⟩
      have h0 := congrFun (hwin_per (n - (M + a))) ⟨0, hd_pos⟩
      dsimp only [win] at h0
      have hl : M + (a + (n - (M + a)) + p) + 0 = n + p := by omega
      have hr : M + (a + (n - (M + a))) + 0 = n := by omega
      rw [hl, hr] at h0
      exact h0
  · rintro ⟨N, p, hp, hper⟩
    let B : Polynomial F := 1 - Polynomial.X ^ p
    have hB_ne : B ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff p) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_X_pow] at h1
      have hp0 : p ≠ 0 := by omega
      simp only [hp0, ↓reduceIte, zero_sub] at h1
      exact one_ne_zero (neg_eq_zero.mp h1)
    let A : Polynomial F :=
      ∑ i ∈ Finset.range (N + p), Polynomial.monomial i ((polyToSeries B * f).coeff i)
    refine ⟨A, B, hB_ne, ?_⟩
    ext n
    change (polyToSeries B * f).coeff n = A.coeff n
    dsimp only [A]
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n < N + p
    · rw [Finset.sum_eq_single n]
      · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
      · intro i _ hi
        simp only [Polynomial.coeff_monomial_apply, hi, ↓reduceIte]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr hn))
    · have hzero_sum :
          ∑ i ∈ Finset.range (N + p),
              (Polynomial.monomial i ((polyToSeries B * f).coeff i)).coeff n = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : i < N + p := Finset.mem_range.mp hi
        have hne : i ≠ n := by omega
        simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]
      rw [hzero_sum]
      dsimp only [B]
      rw [map_sub, map_one, map_pow, (polyToSeries_spec (R := F)).right.left, sub_mul, one_mul,
        formalSeries_coeff_sub, coeff_seriesX_pow_mul]
      have hpn : p ≤ n := by omega
      simp only [hpn, ↓reduceIte]
      have hper' := hper (n - p) (by omega)
      rw [Nat.sub_add_cancel hpn] at hper'
      rw [hper', sub_self]
  · rintro ⟨A, B, hB_ne, hBA⟩
    let P : Polynomial (Polynomial F) := Polynomial.C B * Polynomial.X - Polynomial.C A
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
        sub_zero, Polynomial.coeff_zero] at h1
      exact hB_ne h1
    refine ⟨P, hP_ne, ?_⟩
    dsimp only [evalSeriesPoly, P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hBA, sub_self]

private theorem charTwo_add_self (f : FormalSeries (ZMod 2)) : f + f = 0 := by
  ext n
  rw [formalSeries_coeff_add, formalSeries_coeff_zero]
  generalize f.coeff n = x
  fin_cases x <;> rfl

private theorem charTwo_add_sq (f g : FormalSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [ZMod.card, pow_one] using series_pow_card_pow_add f g 1

private def allOnesZMod2 : FormalSeries (ZMod 2) := ⟨fun _ => 1⟩

private theorem one_add_seriesX_mul_allOnes :
    (1 + seriesX (R := ZMod 2)) * allOnesZMod2 = 1 := by
  ext n
  rw [add_mul, one_mul, formalSeries_coeff_add, formalSeries_coeff_one]
  have h1 : (seriesX * allOnesZMod2).coeff n = if 1 ≤ n then 1 else 0 := by
    simpa only [pow_one, allOnesZMod2] using coeff_seriesX_pow_mul (R := ZMod 2) 1 allOnesZMod2 n
  rw [h1]
  cases n with
  | zero =>
    have hnot : ¬ (1 ≤ 0) := by omega
    simp only [↓reduceIte, hnot, add_zero]
    rfl
  | succ m =>
    have hle : 1 ≤ m + 1 := Nat.succ_pos m
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hle, hne, ↓reduceIte, allOnesZMod2]
    rfl

private theorem poly_exists_coeff_ne_zero {R : Type u} [CommRing R] {p : Polynomial R}
    (hp : p ≠ 0) : ∃ n : ℕ, p.coeff n ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun n => hall n))

private noncomputable def polyOrder {R : Type u} [CommRing R] (p : Polynomial R) (hp : p ≠ 0) :
    ℕ :=
  @Nat.find (fun n : ℕ => p.coeff n ≠ 0) (Classical.decPred _) (poly_exists_coeff_ne_zero hp)

private theorem coeff_polyOrder_ne_zero {R : Type u} [CommRing R] {p : Polynomial R} (hp : p ≠ 0) :
    p.coeff (polyOrder p hp) ≠ 0 :=
  @Nat.find_spec (fun n : ℕ => p.coeff n ≠ 0) (Classical.decPred _) (poly_exists_coeff_ne_zero hp)

private theorem coeff_eq_zero_of_lt_polyOrder {R : Type u} [CommRing R] {p : Polynomial R}
    (hp : p ≠ 0) {n : ℕ} (hn : n < polyOrder p hp) : p.coeff n = 0 := by
  by_contra hne
  exact @Nat.find_min (fun k : ℕ => p.coeff k ≠ 0) (Classical.decPred _)
    (poly_exists_coeff_ne_zero hp) n hn hne

private theorem polyOrder_mul {R : Type u} [CommRing R] [IsDomain R] {p q : Polynomial R}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    polyOrder (p * q) (mul_ne_zero hp hq) = polyOrder p hp + polyOrder q hq := by
  have hpq := mul_ne_zero hp hq
  let i0 := polyOrder p hp
  let j0 := polyOrder q hq
  have hnz : (p * q).coeff (i0 + j0) ≠ 0 := by
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) (i0 + j0),
      Finset.sum_eq_single i0]
    · simp only [Nat.add_sub_cancel_left]
      exact mul_ne_zero (coeff_polyOrder_ne_zero hp) (coeff_polyOrder_ne_zero hq)
    · intro i hi hne
      have hle : i ≤ i0 + j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [coeff_eq_zero_of_lt_polyOrder hp hlt, zero_mul]
      · rw [coeff_eq_zero_of_lt_polyOrder hq (show i0 + j0 - i < j0 by omega), mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hle : polyOrder (p * q) hpq ≤ i0 + j0 := by
    by_contra hgt
    exact hnz (coeff_eq_zero_of_lt_polyOrder hpq (by omega))
  have hge : i0 + j0 ≤ polyOrder (p * q) hpq := by
    by_contra hlt
    have hzero : (p * q).coeff (polyOrder (p * q) hpq) = 0 := by
      rw [Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)
          (polyOrder (p * q) hpq)]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hile : i ≤ polyOrder (p * q) hpq := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi0 : i < i0
      · rw [coeff_eq_zero_of_lt_polyOrder hp hi0, zero_mul]
      · rw [coeff_eq_zero_of_lt_polyOrder hq (show polyOrder (p * q) hpq - i < j0 by omega),
          mul_zero]
    exact coeff_polyOrder_ne_zero hpq hzero
  omega

private theorem polyOrder_sq {R : Type u} [CommRing R] [IsDomain R] {p : Polynomial R}
    (hp : p ≠ 0) :
    polyOrder (p ^ 2) (pow_ne_zero 2 hp) = 2 * polyOrder p hp := by
  have h1 : polyOrder (p * p) (mul_ne_zero hp hp) = polyOrder p hp + polyOrder p hp :=
    polyOrder_mul hp hp
  have h2 : polyOrder (p ^ 2) (pow_ne_zero 2 hp) = polyOrder (p * p) (mul_ne_zero hp hp) := by
    have hsq : p ^ 2 = p * p := sq p
    have hle1 : polyOrder (p ^ 2) (pow_ne_zero 2 hp) ≤ polyOrder (p * p) (mul_ne_zero hp hp) := by
      by_contra hgt
      have h0 := coeff_eq_zero_of_lt_polyOrder (pow_ne_zero 2 hp)
        (n := polyOrder (p * p) (mul_ne_zero hp hp)) (by omega)
      rw [hsq] at h0
      exact coeff_polyOrder_ne_zero (mul_ne_zero hp hp) h0
    have hle2 : polyOrder (p * p) (mul_ne_zero hp hp) ≤ polyOrder (p ^ 2) (pow_ne_zero 2 hp) := by
      by_contra hgt
      have h0 := coeff_eq_zero_of_lt_polyOrder (mul_ne_zero hp hp)
        (n := polyOrder (p ^ 2) (pow_ne_zero 2 hp)) (by omega)
      rw [← hsq] at h0
      exact coeff_polyOrder_ne_zero (pow_ne_zero 2 hp) h0
    omega
  omega

private theorem polyOrder_X_pow {R : Type u} [CommRing R] [IsDomain R] (m : ℕ) :
    polyOrder ((Polynomial.X : Polynomial R) ^ m) (pow_ne_zero m Polynomial.X_ne_zero) = m := by
  have hne : (Polynomial.X : Polynomial R) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hle : polyOrder _ hne ≤ m := by
    by_contra hgt
    have h0 := coeff_eq_zero_of_lt_polyOrder hne (n := m) (by omega)
    rw [Polynomial.coeff_X_pow_self] at h0
    exact one_ne_zero h0
  have hge : m ≤ polyOrder _ hne := by
    by_contra hlt
    have hnz := coeff_polyOrder_ne_zero hne
    rw [Polynomial.coeff_X_pow] at hnz
    have hneq : polyOrder _ hne ≠ m := by omega
    simp only [hneq, ↓reduceIte] at hnz
    exact hnz rfl
  omega

private theorem polyOrder_eq_zero_of_coeff_zero_ne_zero {R : Type u} [CommRing R]
    {q : Polynomial R} (hq0 : q.coeff 0 ≠ 0) :
    polyOrder q (fun h => hq0 (by rw [h, Polynomial.coeff_zero])) = 0 := by
  have hq : q ≠ 0 := fun h => hq0 (by rw [h, Polynomial.coeff_zero])
  by_contra hpos
  exact hq0 (coeff_eq_zero_of_lt_polyOrder hq (n := 0) (by omega))

private theorem zmod2_one_add_one_poly : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_zero]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]; rfl
  · simp only [hn, ↓reduceIte, add_zero]

private theorem no_quad_poly_sol_odd_shift {k : ℕ} (hk : 1 ≤ k) {q : Polynomial (ZMod 2)}
    (hq0 : q.coeff 0 ≠ 0) (a c : Polynomial (ZMod 2)) (hc : c ≠ 0)
    (heq : Polynomial.X ^ (2 * k + 1) * a ^ 2 + Polynomial.X ^ (2 * k) * a * c + q * c ^ 2 = 0) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_ne : q ≠ 0 := fun h => hq0 (by rw [h, Polynomial.coeff_zero])
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have ht3_ne : q * c ^ 2 ≠ 0 := mul_ne_zero hq_ne hc2_ne
  by_cases ha : a = 0
  · subst ha
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add] at heq
    exact ht3_ne heq
  · have hX1_ne : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * k + 1) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have hX2_ne : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * k) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have ht1_ne : Polynomial.X ^ (2 * k + 1) * a ^ 2 ≠ 0 := mul_ne_zero hX1_ne (pow_ne_zero 2 ha)
    have ht2_ne : Polynomial.X ^ (2 * k) * a * c ≠ 0 := mul_ne_zero (mul_ne_zero hX2_ne ha) hc
    let va := polyOrder a ha
    let vc := polyOrder c hc
    have ho1 : polyOrder (Polynomial.X ^ (2 * k + 1) * a ^ 2) ht1_ne = 2 * k + 1 + 2 * va := by
      rw [polyOrder_mul hX1_ne (pow_ne_zero 2 ha), polyOrder_X_pow, polyOrder_sq ha]
    have ho2 : polyOrder (Polynomial.X ^ (2 * k) * a * c) ht2_ne = 2 * k + va + vc := by
      rw [polyOrder_mul (mul_ne_zero hX2_ne ha) hc, polyOrder_mul hX2_ne ha, polyOrder_X_pow]
    have ho3 : polyOrder (q * c ^ 2) ht3_ne = 2 * vc := by
      rw [polyOrder_mul hq_ne hc2_ne, polyOrder_eq_zero_of_coeff_zero_ne_zero hq0,
        polyOrder_sq hc, zero_add]
    have hstrict :
        (2 * k + 1 + 2 * va < 2 * k + va + vc ∧ 2 * k + 1 + 2 * va < 2 * vc) ∨
        (2 * k + va + vc < 2 * k + 1 + 2 * va ∧ 2 * k + va + vc < 2 * vc) ∨
        (2 * vc < 2 * k + 1 + 2 * va ∧ 2 * vc < 2 * k + va + vc) := by
      omega
    rcases hstrict with ⟨h12, h13⟩ | ⟨h21, h23⟩ | ⟨h31, h32⟩
    · have h0 := congrArg (fun p => p.coeff (2 * k + 1 + 2 * va)) heq
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_zero,
        coeff_eq_zero_of_lt_polyOrder ht2_ne (by omega),
        coeff_eq_zero_of_lt_polyOrder ht3_ne (by omega), add_zero, add_zero] at h0
      exact coeff_polyOrder_ne_zero ht1_ne (by rw [ho1]; exact h0)
    · have h0 := congrArg (fun p => p.coeff (2 * k + va + vc)) heq
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_zero,
        coeff_eq_zero_of_lt_polyOrder ht1_ne (by omega),
        coeff_eq_zero_of_lt_polyOrder ht3_ne (by omega), zero_add, add_zero] at h0
      exact coeff_polyOrder_ne_zero ht2_ne (by rw [ho2]; exact h0)
    · have h0 := congrArg (fun p => p.coeff (2 * vc)) heq
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_zero,
        coeff_eq_zero_of_lt_polyOrder ht1_ne (by omega),
        coeff_eq_zero_of_lt_polyOrder ht2_ne (by omega), zero_add, zero_add] at h0
      exact coeff_polyOrder_ne_zero ht3_ne (by rw [ho3]; exact h0)

private theorem not_isRationalSeries_of_odd_shift_quad {k m : ℕ} (hk : 1 ≤ k)
    {S : FormalSeries (ZMod 2)}
    (hquad : (1 + seriesX) ^ (2 * k + 1) * S ^ 2 + (1 + seriesX) ^ (2 * k) * S +
      seriesX ^ m = 0) :
    ¬ IsRationalSeries S := by
  rintro ⟨A, C, hC_ne, hCA⟩
  have hpoly0 :
      (1 + Polynomial.X) ^ (2 * k + 1) * A ^ 2 + (1 + Polynomial.X) ^ (2 * k) * A * C +
        Polynomial.X ^ m * C ^ 2 = 0 := by
    apply (polyToSeries_spec (R := ZMod 2)).right.right
    rw [map_zero, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_pow, map_pow, map_pow, map_add, map_one,
      (polyToSeries_spec (R := ZMod 2)).right.left, ← hCA]
    have hfactor :
        (1 + seriesX) ^ (2 * k + 1) * (polyToSeries C * S) ^ 2 +
            (1 + seriesX) ^ (2 * k) * (polyToSeries C * S) * polyToSeries C +
            seriesX ^ m * polyToSeries C ^ 2 =
          polyToSeries C ^ 2 *
            ((1 + seriesX) ^ (2 * k + 1) * S ^ 2 + (1 + seriesX) ^ (2 * k) * S +
              seriesX ^ m) := by
      ring
    rw [hfactor, hquad, mul_zero]
  let a := A.comp (Polynomial.X + 1)
  let c := C.comp (Polynomial.X + 1)
  have h1X : (1 + Polynomial.X : Polynomial (ZMod 2)).comp (Polynomial.X + 1) = Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    calc (1 : Polynomial (ZMod 2)) + (Polynomial.X + 1) = (1 + 1) + Polynomial.X := by ring
      _ = Polynomial.X := by rw [zmod2_one_add_one_poly, zero_add]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hC_ne
    have hinv : (C.comp (Polynomial.X + 1)).comp (Polynomial.X + 1) = C := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
      have hX : (Polynomial.X + 1 : Polynomial (ZMod 2)) + 1 = Polynomial.X := by
        rw [add_assoc, zmod2_one_add_one_poly, add_zero]
      rw [hX, Polynomial.comp_X]
    dsimp only [c] at hc0
    rw [← hinv, hc0, Polynomial.zero_comp]
  have hcomp := congrArg (fun p => p.comp (Polynomial.X + 1)) hpoly0
  rw [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp, h1X,
    Polynomial.X_comp] at hcomp
  have hq0 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ m).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, zero_add, one_pow]
    exact one_ne_zero
  exact no_quad_poly_sol_odd_shift hk hq0 a c hc_ne hcomp

private theorem isAlgebraicSeries_of_odd_shift_quad {k m : ℕ} {S : FormalSeries (ZMod 2)}
    (hquad : (1 + seriesX) ^ (2 * k + 1) * S ^ 2 + (1 + seriesX) ^ (2 * k) * S +
      seriesX ^ m = 0) :
    IsAlgebraicSeries S := by
  let P : Polynomial (Polynomial (ZMod 2)) :=
    Polynomial.C ((1 + Polynomial.X) ^ (2 * k + 1)) * Polynomial.X ^ 2 +
      Polynomial.C ((1 + Polynomial.X) ^ (2 * k)) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ m)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc2 := congrArg (fun q => q.coeff 2) h0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte,
      show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ 0 by omega, add_zero] at hc2
    have hzero : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * k + 1)).coeff 0 = 0 := by
      rw [hc2, Polynomial.coeff_zero]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow] at hzero
    exact one_ne_zero hzero
  refine ⟨P, hP_ne, ?_⟩
  dsimp only [evalSeriesPoly, P]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, map_pow, map_pow, map_pow, map_add, map_one,
    (polyToSeries_spec (R := ZMod 2)).right.left]
  exact hquad

private theorem foldl_natDigitsLSD_two_eq {α : Type u} {S : Type v}
    (A : FiniteLSDAutomaton 2 (le_refl 2) α S) (spec : S → ℕ → α)
    (h0 : ∀ s : S, A.out s = spec s 0)
    (hstep : ∀ (m : ℕ) (s : S),
      (1 ≤ m → spec (A.step s ⟨0, by omega⟩) m = spec s (2 * m)) ∧
      spec (A.step s ⟨1, by omega⟩) m = spec s (2 * m + 1)) :
    ∀ (n : ℕ) (s : S), A.out ((natDigitsLSD 2 (le_refl 2) n).foldl A.step s) = spec s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s
    cases n with
    | zero =>
      rw [(natDigitsLSD_spec 2 (le_refl 2)).left, List.foldl_nil]
      exact h0 s
    | succ m =>
      rw [(natDigitsLSD_spec 2 (le_refl 2)).right.left (m + 1) (Nat.succ_pos m), List.foldl_cons]
      have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      rw [ih ((m + 1) / 2) hdiv_lt]
      have hmod_cases : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
      rcases hmod_cases with hm0 | hm1
      · have hd : (⟨(m + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext hm0
        have hm_pos : 1 ≤ (m + 1) / 2 := by omega
        have h2m : 2 * ((m + 1) / 2) = m + 1 := by omega
        rw [hd, (hstep ((m + 1) / 2) s).left hm_pos, h2m]
      · have hd : (⟨(m + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext hm1
        have h2m : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
        rw [hd, (hstep ((m + 1) / 2) s).right, h2m]

/-- Thue–Morse binary parity sequence `tmBit n ∈ ZMod 2` (parity of binary digit sum of `n`). -/
@[expose] def tmBit : ℕ → ZMod 2 := fun n => ((Nat.digits 2 n).sum : ZMod 2)

/-- Formal power series of the Thue–Morse sequence over `ZMod 2`. -/
@[expose] def tmSeries : FormalSeries (ZMod 2) := ⟨tmBit⟩

/-- Thue–Morse recurrence, exact quadratic equation `(1 + X)^3 * T^2 + (1 + X)^2 * T + X = 0`,
2-state `2`-automaticity, and irrationality over `(ZMod 2)[X]`. -/
theorem tmSeries_algebraic_and_not_rational :
    tmBit 0 = 0 ∧
    (∀ n : ℕ, tmBit (2 * n) = tmBit n ∧ tmBit (2 * n + 1) = tmBit n + 1) ∧
    (1 + seriesX) ^ 3 * tmSeries ^ 2 + (1 + seriesX) ^ 2 * tmSeries + seriesX = 0 ∧
    IsAlgebraicSeries tmSeries ∧
    (∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 2), ∀ n : ℕ, A.evalNat n = tmBit n) ∧
    ¬ IsRationalSeries tmSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htm0 : tmBit 0 = 0 := by
    dsimp only [tmBit]
    rw [Nat.digits_zero]
    rfl
  have hrec : ∀ n : ℕ, tmBit (2 * n) = tmBit n ∧ tmBit (2 * n + 1) = tmBit n + 1 := by
    intro n
    constructor
    · by_cases hn : n = 0
      · subst hn; rfl
      · dsimp only [tmBit]
        have hd : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
          have := Nat.digits_add 2 (by omega) 0 n (by omega) (Or.inr hn)
          simpa only [zero_add] using this
        rw [hd, List.sum_cons, zero_add]
    · dsimp only [tmBit]
      have hd : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
        have := Nat.digits_add 2 (by omega) 1 n (by omega) (Or.inl (by omega))
        simpa only [add_comm 1 (2 * n)] using this
      rw [hd, List.sum_cons, Nat.cast_add, Nat.cast_one, add_comm]
  have hquad :
      (1 + seriesX) ^ 3 * tmSeries ^ 2 + (1 + seriesX) ^ 2 * tmSeries + seriesX = 0 := by
    have hc0 : cartierOp 2 0 tmSeries = tmSeries := by
      ext n
      exact (hrec n).left
    have hc1 : cartierOp 2 1 tmSeries = tmSeries + allOnesZMod2 := by
      ext n
      exact (hrec n).right
    have hsec := (cartierOp_section_semilinear_and_iter (F := ZMod 2)).left tmSeries
    rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      hc0, hc1, charTwo_add_sq] at hsec
    have hmul := congrArg (fun s => (1 + seriesX) ^ 2 * s) hsec
    have hmul_rhs :
        (1 + seriesX) ^ 2 * (tmSeries ^ 2 + seriesX * (tmSeries ^ 2 + allOnesZMod2 ^ 2)) =
          (1 + seriesX) ^ 3 * tmSeries ^ 2 + seriesX := by
      have hall2 : (1 + seriesX) ^ 2 * allOnesZMod2 ^ 2 = 1 := by
        rw [← mul_pow, one_add_seriesX_mul_allOnes, one_pow]
      calc (1 + seriesX) ^ 2 * (tmSeries ^ 2 + seriesX * (tmSeries ^ 2 + allOnesZMod2 ^ 2))
          = (1 + seriesX) ^ 2 * (1 + seriesX) * tmSeries ^ 2 +
              seriesX * ((1 + seriesX) ^ 2 * allOnesZMod2 ^ 2) := by ring
        _ = (1 + seriesX) ^ 3 * tmSeries ^ 2 + seriesX := by
            rw [hall2, mul_one]
            ring
    rw [hmul_rhs] at hmul
    have hsum := congrArg (fun s => (1 + seriesX) ^ 2 * tmSeries + s) hmul
    rw [charTwo_add_self] at hsum
    have hrearr :
        (1 + seriesX) ^ 2 * tmSeries + ((1 + seriesX) ^ 3 * tmSeries ^ 2 + seriesX) =
          (1 + seriesX) ^ 3 * tmSeries ^ 2 + (1 + seriesX) ^ 2 * tmSeries + seriesX := by ring
    rw [hrearr] at hsum
    exact hsum.symm
  have halg : IsAlgebraicSeries tmSeries :=
    isAlgebraicSeries_of_odd_shift_quad (k := 1) (m := 1) (by simpa only [pow_one] using hquad)
  have hauto : ∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 2),
      ∀ n : ℕ, A.evalNat n = tmBit n := by
    let A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 2) :=
      { start := 0
        step := fun s d => if d.val = 0 then s else ⟨1 - s.val, by omega⟩
        out := fun s => (s.val : ZMod 2)
        zero_out := fun s => by dsimp only; simp only [↓reduceIte] }
    have hfold := foldl_natDigitsLSD_two_eq A (fun s n => A.out s + tmBit n)
      (fun s => by rw [htm0, add_zero])
      (fun m s => by
        constructor
        · intro _
          rw [(hrec m).left]
          rfl
        · have hstep1 : A.out (A.step s ⟨1, by omega⟩) = A.out s + 1 := by
            dsimp only [A]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            fin_cases s <;> rfl
          rw [hstep1, (hrec m).right]
          ring)
    refine ⟨A, fun n => ?_⟩
    dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits]
    rw [hfold n A.start]
    change (0 : ZMod 2) + tmBit n = tmBit n
    rw [zero_add]
  have hnot_rat : ¬ IsRationalSeries tmSeries :=
    not_isRationalSeries_of_odd_shift_quad (k := 1) (m := 1) (le_refl 1)
      (by simpa only [pow_one] using hquad)
  exact ⟨htm0, hrec, hquad, halg, hauto, hnot_rat⟩

/-- Rudin–Shapiro (W. Rudin 1959; H. S. Shapiro 1951) sequence `rudinShapiroBit n ∈ ZMod 2`
(parity of occurrences of `11` in binary `n`). -/
@[expose] def rudinShapiroBit : ℕ → ZMod 2 :=
  fun n => (((Finset.range n).filter fun k => (n / 2 ^ k) % 4 = 3).card : ZMod 2)

/-- Formal power series of the Rudin–Shapiro sequence over `ZMod 2`. -/
@[expose] def rudinShapiroSeries : FormalSeries (ZMod 2) := ⟨rudinShapiroBit⟩

private theorem rudinShapiroBit_filter_eq {n M : ℕ} (hM : n ≤ M) :
    (Finset.range M).filter (fun k => (n / 2 ^ k) % 4 = 3) =
      (Finset.range n).filter (fun k => (n / 2 ^ k) % 4 = 3) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hk⟩
    refine ⟨?_, hk⟩
    by_contra hge
    have hpow : n < 2 ^ k := lt_of_lt_of_le (Nat.lt_two_pow_self (n := n))
      (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hpow] at hk
    omega
  · rintro ⟨hk1, hk2⟩
    exact ⟨lt_of_lt_of_le hk1 hM, hk2⟩

private theorem rudinShapiroBit_two_mul_add (m b : ℕ) (hb : b < 2) :
    rudinShapiroBit (2 * m + b) =
      rudinShapiroBit m + if (2 * m + b) % 4 = 3 then 1 else 0 := by
  dsimp only [rudinShapiroBit]
  let S := (Finset.range (2 * m + b + 1)).filter (fun k => ((2 * m + b) / 2 ^ k) % 4 = 3)
  let T := (Finset.range (2 * m + b)).filter (fun k => (m / 2 ^ k) % 4 = 3)
  have hS_eq : (Finset.range (2 * m + b)).filter (fun k => ((2 * m + b) / 2 ^ k) % 4 = 3) = S :=
    (rudinShapiroBit_filter_eq (by omega)).symm
  have hT_eq : (Finset.range m).filter (fun k => (m / 2 ^ k) % 4 = 3) = T :=
    (rudinShapiroBit_filter_eq (by omega)).symm
  rw [hS_eq, hT_eq]
  have hdiv_succ : ∀ k : ℕ, (2 * m + b) / 2 ^ (k + 1) = m / 2 ^ k := by
    intro k
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb,
      add_zero]
  have hS_split : S = (if (2 * m + b) % 4 = 3 then ({0} : Finset ℕ) else ∅) ∪ T.image (· + 1) := by
    ext k
    simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.succ_ne_zero, and_false, exists_false, or_false,
        Nat.succ_pos, true_and]
      by_cases h3 : (2 * m + b) % 4 = 3
      · simp only [h3, ↓reduceIte, Finset.mem_singleton]
      · simp only [h3, ↓reduceIte, Finset.notMem_empty]
    | succ j =>
      have hnot0 : j + 1 ∉ (if (2 * m + b) % 4 = 3 then ({0} : Finset ℕ) else ∅) := by
        split_ifs
        · simp only [Finset.mem_singleton, Nat.succ_ne_zero, not_false_eq_true]
        · exact Finset.notMem_empty _
      simp only [hnot0, false_or, hdiv_succ, Nat.add_right_cancel_iff, exists_eq_right]
      constructor
      · rintro ⟨hj, h3⟩; exact ⟨by omega, h3⟩
      · rintro ⟨hj, h3⟩; exact ⟨by omega, h3⟩
  have hdisj :
      Disjoint (if (2 * m + b) % 4 = 3 then ({0} : Finset ℕ) else ∅) (T.image (· + 1)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    split_ifs at hx
    · exact Nat.succ_ne_zero j (Finset.mem_singleton.mp hx)
    · exact Finset.notMem_empty _ hx
  rw [hS_split, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective T (fun _ _ h => Nat.succ.inj h), Nat.cast_add, add_comm]
  congr 1
  by_cases h3 : (2 * m + b) % 4 = 3
  · simp only [h3, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
  · simp only [h3, ↓reduceIte, Finset.card_empty, Nat.cast_zero]

/-- W. Rudin (1959) and H. S. Shapiro (1951) recurrence, exact quadratic equation
`(1 + X)^5 * R^2 + (1 + X)^4 * R + X^3 = 0`, 4-state `2`-automaticity, and irrationality over
`(ZMod 2)[X]`. -/
theorem rudinShapiroSeries_algebraic_and_not_rational :
    rudinShapiroBit 0 = 0 ∧
    (∀ n : ℕ,
      rudinShapiroBit (2 * n) = rudinShapiroBit n ∧
      rudinShapiroBit (4 * n + 1) = rudinShapiroBit n ∧
      rudinShapiroBit (4 * n + 3) = rudinShapiroBit (2 * n + 1) + 1) ∧
    (1 + seriesX) ^ 5 * rudinShapiroSeries ^ 2 + (1 + seriesX) ^ 4 * rudinShapiroSeries +
      seriesX ^ 3 = 0 ∧
    IsAlgebraicSeries rudinShapiroSeries ∧
    (∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 4),
      ∀ n : ℕ, A.evalNat n = rudinShapiroBit n) ∧
    ¬ IsRationalSeries rudinShapiroSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrs0 : rudinShapiroBit 0 = 0 := by
    dsimp only [rudinShapiroBit]
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
  have hrec : ∀ n : ℕ,
      rudinShapiroBit (2 * n) = rudinShapiroBit n ∧
      rudinShapiroBit (4 * n + 1) = rudinShapiroBit n ∧
      rudinShapiroBit (4 * n + 3) = rudinShapiroBit (2 * n + 1) + 1 := by
    intro n
    have h2n : rudinShapiroBit (2 * n) = rudinShapiroBit n := by
      have h := rudinShapiroBit_two_mul_add n 0 (by omega)
      have hne : (2 * n) % 4 ≠ 3 := by omega
      simpa only [add_zero, hne, ↓reduceIte] using h
    have h4n1 : rudinShapiroBit (4 * n + 1) = rudinShapiroBit n := by
      have h := rudinShapiroBit_two_mul_add (2 * n) 1 (by omega)
      have hne : (2 * (2 * n) + 1) % 4 ≠ 3 := by omega
      have h4 : 2 * (2 * n) + 1 = 4 * n + 1 := by omega
      rw [h4] at h hne
      simpa only [hne, ↓reduceIte, add_zero, h2n] using h
    have h4n3 : rudinShapiroBit (4 * n + 3) = rudinShapiroBit (2 * n + 1) + 1 := by
      have h := rudinShapiroBit_two_mul_add (2 * n + 1) 1 (by omega)
      have h3 : (2 * (2 * n + 1) + 1) % 4 = 3 := by omega
      have h4 : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by omega
      rw [h4] at h h3
      simpa only [h3, ↓reduceIte] using h
    exact ⟨h2n, h4n1, h4n3⟩
  have hquad :
      (1 + seriesX) ^ 5 * rudinShapiroSeries ^ 2 + (1 + seriesX) ^ 4 * rudinShapiroSeries +
        seriesX ^ 3 = 0 := by
    let R := rudinShapiroSeries
    let R1 := cartierOp 2 1 R
    have hR0 : cartierOp 2 0 R = R := by
      ext n; exact (hrec n).left
    have hR10 : cartierOp 2 0 R1 = R := by
      ext n
      change rudinShapiroBit (2 * (2 * n + 0) + 1) = rudinShapiroBit n
      have h4 : 2 * (2 * n + 0) + 1 = 4 * n + 1 := by omega
      rw [h4]
      exact (hrec n).right.left
    have hR11 : cartierOp 2 1 R1 = R1 + allOnesZMod2 := by
      ext n
      change rudinShapiroBit (2 * (2 * n + 1) + 1) = rudinShapiroBit (2 * n + 1) + 1
      have h4 : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by omega
      rw [h4]
      exact (hrec n).right.right
    have hsecR := (cartierOp_section_semilinear_and_iter (F := ZMod 2)).left R
    rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      hR0] at hsecR
    have hsecR1 := (cartierOp_section_semilinear_and_iter (F := ZMod 2)).left R1
    rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      hR10, hR11, charTwo_add_sq] at hsecR1
    have hR1_eq : R1 = R + seriesX * allOnesZMod2 ^ 2 := by
      calc R1 = R ^ 2 + seriesX * (R1 ^ 2 + allOnesZMod2 ^ 2) := hsecR1
        _ = (R ^ 2 + seriesX * R1 ^ 2) + seriesX * allOnesZMod2 ^ 2 := by ring
        _ = R + seriesX * allOnesZMod2 ^ 2 := by rw [← hsecR]
    have hR_eq : R = (1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4 := by
      calc R = R ^ 2 + seriesX * (R + seriesX * allOnesZMod2 ^ 2) ^ 2 := by
            conv_lhs => rw [hsecR]
            change R ^ 2 + seriesX * R1 ^ 2 = _
            rw [hR1_eq]
        _ = R ^ 2 + seriesX * (R ^ 2 + (seriesX * allOnesZMod2 ^ 2) ^ 2) := by
            rw [charTwo_add_sq]
        _ = (1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4 := by ring
    have hmul := congrArg (fun s => (1 + seriesX) ^ 4 * s) hR_eq
    have hmul_rhs :
        (1 + seriesX) ^ 4 * ((1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4) =
          (1 + seriesX) ^ 5 * R ^ 2 + seriesX ^ 3 := by
      have hall4 : (1 + seriesX) ^ 4 * allOnesZMod2 ^ 4 = 1 := by
        rw [← mul_pow, one_add_seriesX_mul_allOnes, one_pow]
      calc (1 + seriesX) ^ 4 * ((1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4)
          = (1 + seriesX) ^ 4 * (1 + seriesX) * R ^ 2 +
              seriesX ^ 3 * ((1 + seriesX) ^ 4 * allOnesZMod2 ^ 4) := by ring
        _ = (1 + seriesX) ^ 5 * R ^ 2 + seriesX ^ 3 := by
            rw [hall4, mul_one]
            ring
    rw [hmul_rhs] at hmul
    have hsum := congrArg (fun s => (1 + seriesX) ^ 4 * R + s) hmul
    rw [charTwo_add_self] at hsum
    have hrearr :
        (1 + seriesX) ^ 4 * R + ((1 + seriesX) ^ 5 * R ^ 2 + seriesX ^ 3) =
          (1 + seriesX) ^ 5 * R ^ 2 + (1 + seriesX) ^ 4 * R + seriesX ^ 3 := by ring
    rw [hrearr] at hsum
    exact hsum.symm
  have halg : IsAlgebraicSeries rudinShapiroSeries :=
    isAlgebraicSeries_of_odd_shift_quad (k := 2) (m := 3) hquad
  have hauto : ∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 4),
      ∀ n : ℕ, A.evalNat n = rudinShapiroBit n := by
    let A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 4) :=
      { start := 0
        step := fun s d =>
          if d.val = 0 then ⟨(s.val / 2) * 2, by have := s.isLt; omega⟩
          else
            let par := (s.val / 2 + s.val % 2) % 2
            ⟨par * 2 + 1, by omega⟩
        out := fun s => ((s.val / 2 : ℕ) : ZMod 2)
        zero_out := fun s => by
          dsimp only
          simp only [↓reduceIte]
          congr 1
          have := s.isLt
          omega }
    have hfold := foldl_natDigitsLSD_two_eq A
      (fun s n => A.out s + (if s.val % 2 = 1 ∧ n % 2 = 1 then 1 else 0) + rudinShapiroBit n)
      (fun s => by
        rw [hrs0]
        simp only [Nat.zero_mod, Nat.zero_ne_one, and_false, ↓reduceIte, add_zero])
      (fun m s => by
        constructor
        · intro _
          have hstep_out : A.out (A.step s ⟨0, by omega⟩) = A.out s := A.zero_out s
          have hstep_mod : (A.step s ⟨0, by omega⟩).val % 2 = 0 := by
            dsimp only [A]; simp only [↓reduceIte]; omega
          have hm2 : (2 * m) % 2 = 0 := by omega
          rw [hstep_out, hstep_mod, hm2, (hrec m).left]
          simp only [Nat.zero_ne_one, false_and, and_false, ↓reduceIte]
        · have hstep_out : A.out (A.step s ⟨1, by omega⟩) =
              A.out s + (if s.val % 2 = 1 then 1 else 0) := by
            dsimp only [A]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            fin_cases s <;> rfl
          have hstep_mod : (A.step s ⟨1, by omega⟩).val % 2 = 1 := by
            dsimp only [A]; simp only [Nat.one_ne_zero, ↓reduceIte]; omega
          have hm2 : (2 * m + 1) % 2 = 1 := by omega
          have hiff : m % 2 = 1 ↔ (2 * m + 1) % 4 = 3 := by omega
          rw [hstep_out, hstep_mod, hm2, rudinShapiroBit_two_mul_add m 1 (by omega)]
          simp only [true_and, and_true, hiff]
          ring)
    refine ⟨A, fun n => ?_⟩
    dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits]
    rw [hfold n A.start]
    have h0 : A.out A.start = 0 := by dsimp only [A]; rfl
    have hm0 : A.start.val % 2 = 0 := by dsimp only [A]; rfl
    rw [h0, hm0]
    simp only [Nat.zero_ne_one, false_and, ↓reduceIte, zero_add]
  have hnot_rat : ¬ IsRationalSeries rudinShapiroSeries :=
    not_isRationalSeries_of_odd_shift_quad (k := 2) (m := 3) (by omega) hquad
  exact ⟨hrs0, hrec, hquad, halg, hauto, hnot_rat⟩

/-- L. E. Baum & M. M. Sweet's (1976) sequence `baumSweetBit n ∈ ZMod 2` (`1` iff the binary
expansion of `n` contains no maximal block of `0` digits of odd length, with `baumSweetBit 0 = 1`).
-/
@[expose] def baumSweetBit (n : ℕ) : ZMod 2 :=
  Nat.rec (motive := fun _ => ℕ → ZMod 2)
    (fun _ => 1)
    (fun _ ih m =>
      match m with
      | 0 => 1
      | k + 1 =>
        if (k + 1) % 2 = 1 then ih ((k + 1) / 2)
        else if (k + 1) % 4 = 0 then ih ((k + 1) / 4)
        else 0)
    n n

private theorem baumSweetBit_rec_indep :
    ∀ fuel1 fuel2 m : ℕ, m ≤ fuel1 → m ≤ fuel2 →
      Nat.rec (motive := fun _ => ℕ → ZMod 2)
        (fun _ => 1)
        (fun _ ih t =>
          match t with
          | 0 => 1
          | k + 1 =>
            if (k + 1) % 2 = 1 then ih ((k + 1) / 2)
            else if (k + 1) % 4 = 0 then ih ((k + 1) / 4)
            else 0)
        fuel1 m =
      Nat.rec (motive := fun _ => ℕ → ZMod 2)
        (fun _ => 1)
        (fun _ ih t =>
          match t with
          | 0 => 1
          | k + 1 =>
            if (k + 1) % 2 = 1 then ih ((k + 1) / 2)
            else if (k + 1) % 4 = 0 then ih ((k + 1) / 4)
            else 0)
        fuel2 m := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 m hm1 _
    have hm0 : m = 0 := by omega
    subst hm0
    cases fuel2 <;> rfl
  | succ f1 ih =>
    intro fuel2 m hm1 hm2
    cases m with
    | zero =>
      cases fuel2 <;> rfl
    | succ k =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        change (if (k + 1) % 2 = 1 then _ else if (k + 1) % 4 = 0 then _ else 0) =
          (if (k + 1) % 2 = 1 then _ else if (k + 1) % 4 = 0 then _ else 0)
        by_cases h1 : (k + 1) % 2 = 1
        · simp only [h1, ↓reduceIte]
          exact ih f2 ((k + 1) / 2) (by omega) (by omega)
        · by_cases h4 : (k + 1) % 4 = 0
          · simp only [h1, h4, ↓reduceIte]
            exact ih f2 ((k + 1) / 4) (by omega) (by omega)
          · simp only [h1, h4, ↓reduceIte]

private theorem baumSweetBit_succ (k : ℕ) :
    baumSweetBit (k + 1) =
      if (k + 1) % 2 = 1 then baumSweetBit ((k + 1) / 2)
      else if (k + 1) % 4 = 0 then baumSweetBit ((k + 1) / 4)
      else 0 := by
  change (if (k + 1) % 2 = 1 then _ else if (k + 1) % 4 = 0 then _ else 0) = _
  by_cases h1 : (k + 1) % 2 = 1
  · simp only [h1, ↓reduceIte]
    exact baumSweetBit_rec_indep k ((k + 1) / 2) ((k + 1) / 2) (by omega) (le_refl _)
  · by_cases h4 : (k + 1) % 4 = 0
    · simp only [h1, h4, ↓reduceIte]
      exact baumSweetBit_rec_indep k ((k + 1) / 4) ((k + 1) / 4) (by omega) (le_refl _)
    · simp only [h1, h4, ↓reduceIte]

/-- Formal power series of the Baum–Sweet sequence over `ZMod 2`. -/
@[expose] def baumSweetSeries : FormalSeries (ZMod 2) := ⟨baumSweetBit⟩

private theorem poly_eq_one_of_isUnit_zmod2 {p : Polynomial (ZMod 2)} (hp : IsUnit p) : p = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hp.exists_right_inv with ⟨q, hpq⟩
  have hp_ne : p ≠ 0 := fun h => by rw [h, zero_mul] at hpq; exact zero_ne_one hpq
  have hq_ne : q ≠ 0 := fun h => by rw [h, mul_zero] at hpq; exact zero_ne_one hpq
  have hdeg : p.natDegree + q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hp_ne hq_ne, hpq, Polynomial.natDegree_one]
  have hp0 : p.natDegree = 0 := by omega
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
  have hc0 : p.coeff 0 ≠ 0 := fun h => hp_ne (by rw [hpC, h, map_zero])
  have hc01 : p.coeff 0 = 0 ∨ p.coeff 0 = 1 := by
    generalize p.coeff 0 = x
    fin_cases x
    · left; rfl
    · right; rfl
  have hc1 : p.coeff 0 = 1 := hc01.resolve_left hc0
  rw [hpC, hc1, map_one]

/-- Baum–Sweet recurrence, exact irreducible cubic equation `B^3 + X * B + 1 = 0` in
`(ZMod 2)[[X]]`, Ore `2`-linearized relation `B^4 + X * B^2 + B = 0`, explicit 3-state
`2`-automaticity, and non-rationality (indeed exact algebraic degree `3`: no nonzero polynomial of
degree `≤ 2` in `Y` over `(ZMod 2)[X]` annihilates `baumSweetSeries`). -/
theorem baumSweetSeries_cubic_algebraic_and_not_quadratic :
    baumSweetBit 0 = 1 ∧
    (∀ n : ℕ,
      baumSweetBit (2 * n + 1) = baumSweetBit n ∧
      baumSweetBit (4 * n) = baumSweetBit n ∧
      baumSweetBit (4 * n + 2) = 0) ∧
    baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1 = 0 ∧
    baumSweetSeries ^ 4 + seriesX * baumSweetSeries ^ 2 + baumSweetSeries = 0 ∧
    IsAlgebraicSeries baumSweetSeries ∧
    (∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 3),
      ∀ n : ℕ, A.evalNat n = baumSweetBit n) ∧
    ¬ IsRationalSeries baumSweetSeries ∧
    ∀ P : Polynomial (Polynomial (ZMod 2)),
      P ≠ 0 → P.natDegree ≤ 2 → evalSeriesPoly P baumSweetSeries ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbs0 : baumSweetBit 0 = 1 := rfl
  have hrec : ∀ n : ℕ,
      baumSweetBit (2 * n + 1) = baumSweetBit n ∧
      baumSweetBit (4 * n) = baumSweetBit n ∧
      baumSweetBit (4 * n + 2) = 0 := by
    intro n
    refine ⟨?_, ?_, ?_⟩
    · have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      rw [baumSweetBit_succ]
      simp only [hmod, ↓reduceIte, hdiv]
    · cases n with
      | zero => rfl
      | succ m =>
        have h4 : 4 * (m + 1) = (4 * m + 3) + 1 := by omega
        have hm2 : (4 * m + 3 + 1) % 2 ≠ 1 := by omega
        have hm4 : (4 * m + 3 + 1) % 4 = 0 := by omega
        have hd4 : (4 * m + 3 + 1) / 4 = m + 1 := by omega
        rw [h4, baumSweetBit_succ]
        simp only [hm2, hm4, ↓reduceIte, hd4]
    · have h4 : 4 * n + 2 = (4 * n + 1) + 1 := by omega
      have hm2 : (4 * n + 1 + 1) % 2 ≠ 1 := by omega
      have hm4 : (4 * n + 1 + 1) % 4 ≠ 0 := by omega
      rw [h4, baumSweetBit_succ]
      simp only [hm2, hm4, ↓reduceIte]
  have hore : baumSweetSeries ^ 4 + seriesX * baumSweetSeries ^ 2 + baumSweetSeries = 0 := by
    let B := baumSweetSeries
    let B0 := cartierOp 2 0 B
    have hB1 : cartierOp 2 1 B = B := by ext n; exact (hrec n).left
    have hB00 : cartierOp 2 0 B0 = B := by
      ext n
      change baumSweetBit (2 * (2 * n + 0) + 0) = baumSweetBit n
      have h4 : 2 * (2 * n + 0) + 0 = 4 * n := by omega
      rw [h4]
      exact (hrec n).right.left
    have hB01 : cartierOp 2 1 B0 = 0 := by
      ext n
      change baumSweetBit (2 * (2 * n + 1) + 0) = 0
      have h4 : 2 * (2 * n + 1) + 0 = 4 * n + 2 := by omega
      rw [h4]
      exact (hrec n).right.right
    have hsecB0 := (cartierOp_section_semilinear_and_iter (F := ZMod 2)).left B0
    rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      hB00, hB01, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hsecB0
    have hsecB := (cartierOp_section_semilinear_and_iter (F := ZMod 2)).left B
    rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      hB1, show cartierOp 2 0 B = B0 from rfl, hsecB0] at hsecB
    have hsum := congrArg (fun s => B + s) hsecB
    rw [charTwo_add_self] at hsum
    have hrearr : B + ((B ^ 2) ^ 2 + seriesX * B ^ 2) = B ^ 4 + seriesX * B ^ 2 + B := by ring
    rw [hrearr] at hsum
    exact hsum.symm
  have hcubic : baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1 = 0 := by
    have hB_ne : baumSweetSeries ≠ 0 := by
      intro h0
      have h1 := congrArg (fun s => s.coeff 0) h0
      change baumSweetBit 0 = 0 at h1
      rw [hbs0] at h1
      exact one_ne_zero h1
    have hfac : baumSweetSeries * (baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1) = 0 := by
      calc baumSweetSeries * (baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1)
          = baumSweetSeries ^ 4 + seriesX * baumSweetSeries ^ 2 + baumSweetSeries := by ring
        _ = 0 := hore
    exact (mul_eq_zero.mp hfac).resolve_left hB_ne
  have halg : IsAlgebraicSeries baumSweetSeries := by
    let P : Polynomial (Polynomial (ZMod 2)) :=
      Polynomial.X ^ 3 + Polynomial.C Polynomial.X * Polynomial.X + 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have h3 := congrArg (fun q => q.coeff 3) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_one, Polynomial.coeff_zero, ↓reduceIte,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega, add_zero] at h3
      exact one_ne_zero h3
    refine ⟨P, hP_ne, ?_⟩
    dsimp only [evalSeriesPoly, P]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one,
      (polyToSeries_spec (R := ZMod 2)).right.left]
    exact hcubic
  have hauto : ∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 3),
      ∀ n : ℕ, A.evalNat n = baumSweetBit n := by
    let A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 3) :=
      { start := 0
        step := fun s d =>
          if d.val = 0 then
            if s.val = 0 then 1 else if s.val = 1 then 0 else 2
          else
            if s.val = 0 then 0 else 2
        out := fun s => if s.val = 2 then 0 else 1
        zero_out := fun s => by fin_cases s <;> rfl }
    let specState : Fin 3 → ℕ → ZMod 2 := fun s n =>
      if s.val = 0 then baumSweetBit n
      else if s.val = 1 then baumSweetBit (2 * n)
      else 0
    have hfold := foldl_natDigitsLSD_two_eq A specState
      (fun s => by fin_cases s <;> simp only [A, specState, mul_zero, hbs0] <;> rfl)
      (fun m s => by
        constructor
        · intro _
          fin_cases s
          · rfl
          · dsimp only [A, specState]
            simp only [↓reduceIte, Nat.one_ne_zero, Fin.val_zero]
            have h4m : 2 * (2 * m) = 4 * m := by omega
            rw [h4m, (hrec m).right.left]
          · rfl
        · fin_cases s
          · dsimp only [A, specState]
            simp only [Nat.one_ne_zero, ↓reduceIte, Fin.val_zero]
            exact ((hrec m).left).symm
          · dsimp only [A, specState]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            have h4m : 2 * (2 * m + 1) = 4 * m + 2 := by omega
            rw [h4m, (hrec m).right.right]
            rfl
          · rfl)
    refine ⟨A, fun n => ?_⟩
    dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits]
    rw [hfold n A.start]
    rfl
  have hnot_deg2 : ∀ P : Polynomial (Polynomial (ZMod 2)),
      P ≠ 0 → P.natDegree ≤ 2 → evalSeriesPoly P baumSweetSeries ≠ 0 := by
    let K := FractionRing (Polynomial (ZMod 2))
    let L := FractionRing (FormalSeries (ZMod 2))
    let : Algebra K L := (polyFracToSeriesFrac (F := ZMod 2)).toAlgebra
    let xK : K := algebraMap (Polynomial (ZMod 2)) K Polynomial.X
    let Q : Polynomial K := Polynomial.X ^ 3 + Polynomial.C xK * Polynomial.X + 1
    have hQ_deg : Q.natDegree = 3 := by
      have hdeg1 : (Polynomial.C xK * Polynomial.X + 1 : Polynomial K).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans Polynomial.natDegree_mul_le (by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add])
        · rw [Polynomial.natDegree_one]; omega
      have hlt : (Polynomial.C xK * Polynomial.X + 1 : Polynomial K).natDegree <
          (Polynomial.X ^ 3 : Polynomial K).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        omega
      have hQ_eq : Q = Polynomial.X ^ 3 + (Polynomial.C xK * Polynomial.X + 1) := by
        dsimp only [Q]; ring
      rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hQ_deg
      omega
    have hQ_no_root : ∀ r : K, Q.eval r ≠ 0 := by
      intro r hr
      obtain ⟨⟨A, C⟩, hAC⟩ :=
        IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial (ZMod 2))) r
      have hC_ne : C.val ≠ 0 :=
        (mem_nonZeroDivisors_iff_ne_zero (M₀ := Polynomial (ZMod 2))).mp C.property
      set g := EuclideanDomain.gcd A C.val
      have hg_ne : g ≠ 0 := fun hg0 => by
        have hd : g ∣ C.val := EuclideanDomain.gcd_dvd_right A C.val
        rw [hg0, zero_dvd_iff] at hd
        exact hC_ne hd
      obtain ⟨A', hA'⟩ := EuclideanDomain.gcd_dvd_left A C.val
      obtain ⟨C', hC'⟩ := EuclideanDomain.gcd_dvd_right A C.val
      have hA'g : A = g * A' := hA'
      have hC'g : C.val = g * C' := hC'
      have hcop : IsCoprime A' C' := by
        set ga := EuclideanDomain.gcdA A C.val
        set gb := EuclideanDomain.gcdB A C.val
        have hbez : g = A * ga + C.val * gb := EuclideanDomain.gcd_eq_gcd_ab A C.val
        rw [hA'g, hC'g] at hbez
        have hmul : g * 1 = g * (ga * A' + gb * C') := by
          calc g * 1 = g := mul_one g
            _ = g * A' * ga + g * C' * gb := hbez
            _ = g * (ga * A' + gb * C') := by ring
        exact ⟨ga, gb, (mul_left_cancel₀ hg_ne hmul).symm⟩
      have hr_mul : algebraMap (Polynomial (ZMod 2)) K C' * r =
          algebraMap (Polynomial (ZMod 2)) K A' := by
        have h1 : algebraMap (Polynomial (ZMod 2)) K C.val * r =
            algebraMap (Polynomial (ZMod 2)) K A := by
          rw [← hAC]
          exact IsLocalization.mk'_spec' K A C
        rw [hA'g, hC'g, map_mul, map_mul, mul_assoc] at h1
        have hgK : algebraMap (Polynomial (ZMod 2)) K g ≠ 0 := fun h0 =>
          hg_ne (IsFractionRing.injective (Polynomial (ZMod 2)) K (by rw [h0, map_zero]))
        exact mul_left_cancel₀ hgK h1
      have heval : r ^ 3 + xK * r + 1 = 0 := by
        simpa only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using hr
      have hpoly0 : A' ^ 3 + Polynomial.X * A' * C' ^ 2 + C' ^ 3 = 0 := by
        apply IsFractionRing.injective (Polynomial (ZMod 2)) K
        rw [map_zero, map_add, map_add, map_pow, map_mul, map_mul, map_pow, map_pow,
          ← hr_mul]
        calc (algebraMap (Polynomial (ZMod 2)) K C' * r) ^ 3 +
              xK * (algebraMap (Polynomial (ZMod 2)) K C' * r) *
                algebraMap (Polynomial (ZMod 2)) K C' ^ 2 +
              algebraMap (Polynomial (ZMod 2)) K C' ^ 3
            = algebraMap (Polynomial (ZMod 2)) K C' ^ 3 * (r ^ 3 + xK * r + 1) := by ring
          _ = 0 := by rw [heval, mul_zero]
      have hC'_dvd : C' ∣ A' ^ 3 := by
        refine ⟨-(Polynomial.X * A' * C' + C' ^ 2), ?_⟩
        have h := eq_neg_of_add_eq_zero_left
          (show A' ^ 3 + (Polynomial.X * A' * C' ^ 2 + C' ^ 3) = 0
            by rw [← add_assoc]; exact hpoly0)
        calc A' ^ 3 = -(Polynomial.X * A' * C' ^ 2 + C' ^ 3) := h
          _ = C' * -(Polynomial.X * A' * C' + C' ^ 2) := by ring
      have hA'_dvd : A' ∣ C' ^ 3 := by
        refine ⟨-(A' ^ 2 + Polynomial.X * C' ^ 2), ?_⟩
        have h := eq_neg_of_add_eq_zero_right hpoly0
        calc C' ^ 3 = -(A' ^ 3 + Polynomial.X * A' * C' ^ 2) := h
          _ = A' * -(A' ^ 2 + Polynomial.X * C' ^ 2) := by ring
      have hC'_unit : IsUnit C' := by
        rcases IsCoprime.pow_left (m := 3) hcop with ⟨u, v, huv⟩
        rcases hC'_dvd with ⟨w, hw⟩
        rw [hw] at huv
        exact isUnit_iff_exists_inv.mpr ⟨u * w + v, by linear_combination huv⟩
      have hA'_unit : IsUnit A' := by
        rcases IsCoprime.pow_right (n := 3) hcop with ⟨u, v, huv⟩
        rcases hA'_dvd with ⟨w, hw⟩
        rw [hw] at huv
        exact isUnit_iff_exists_inv.mpr ⟨u + v * w, by linear_combination huv⟩
      have hA'1 : A' = 1 := poly_eq_one_of_isUnit_zmod2 hA'_unit
      have hC'1 : C' = 1 := poly_eq_one_of_isUnit_zmod2 hC'_unit
      rw [hA'1, hC'1, one_pow, mul_one, one_pow, mul_one] at hpoly0
      have hX0 : (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
        calc (Polynomial.X : Polynomial (ZMod 2))
            = (1 + 1) + Polynomial.X := by rw [zmod2_one_add_one_poly, zero_add]
          _ = 1 + Polynomial.X + 1 := by ring
          _ = 0 := hpoly0
      exact Polynomial.X_ne_zero hX0
    have hQ_irred : Irreducible Q := by
      refine ⟨?_, ?_⟩
      · intro hunit
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
        omega
      · intro U V hUV
        by_contra hneither
        push Not at hneither
        rcases hneither with ⟨hU, hV⟩
        have hU_ne : U ≠ 0 := fun h0 => hQ_ne (by rw [hUV, h0, zero_mul])
        have hV_ne : V ≠ 0 := fun h0 => hQ_ne (by rw [hUV, h0, mul_zero])
        have hU_pos : 1 ≤ U.natDegree := by
          by_contra h0
          have hU0 : U.natDegree = 0 := by omega
          apply hU
          rw [Polynomial.eq_C_of_natDegree_eq_zero hU0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc0 =>
            hU_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hU0, hc0, map_zero])))
        have hV_pos : 1 ≤ V.natDegree := by
          by_contra h0
          have hV0 : V.natDegree = 0 := by omega
          apply hV
          rw [Polynomial.eq_C_of_natDegree_eq_zero hV0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc0 =>
            hV_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hV0, hc0, map_zero])))
        have hsum_deg : U.natDegree + V.natDegree = 3 := by
          rw [← Polynomial.natDegree_mul hU_ne hV_ne, ← hUV, hQ_deg]
        have hlin_root : ∀ W : Polynomial K, W.natDegree = 1 → ∃ r : K, W.eval r = 0 := by
          intro W hW1
          have hW_eq : W = Polynomial.C (W.coeff 1) * Polynomial.X + Polynomial.C (W.coeff 0) :=
            Polynomial.eq_X_add_C_of_degree_le_one
              (Polynomial.degree_le_of_natDegree_le (le_of_eq hW1))
          have hc1 : W.coeff 1 ≠ 0 := by
            rw [← hW1]
            exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
              rw [h0, Polynomial.natDegree_zero] at hW1; omega)
          refine ⟨-(W.coeff 0) * (W.coeff 1)⁻¹, ?_⟩
          conv_lhs => arg 2; rw [hW_eq]
          rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_C]
          calc W.coeff 1 * (-(W.coeff 0) * (W.coeff 1)⁻¹) + W.coeff 0
              = -(W.coeff 0) * (W.coeff 1 * (W.coeff 1)⁻¹) + W.coeff 0 := by ring
            _ = -(W.coeff 0) * 1 + W.coeff 0 := by rw [mul_inv_cancel₀ hc1]
            _ = 0 := by ring
        have hone : U.natDegree = 1 ∨ V.natDegree = 1 := by omega
        rcases hone with hU1 | hV1
        · obtain ⟨r, hr⟩ := hlin_root U hU1
          exact hQ_no_root r (by rw [hUV, Polynomial.eval_mul, hr, zero_mul])
        · obtain ⟨r, hr⟩ := hlin_root V hV1
          exact hQ_no_root r (by rw [hUV, Polynomial.eval_mul, hr, mul_zero])
    intro P hP_ne hP_deg hP_zero
    let PK : Polynomial K := P.map (algebraMap (Polynomial (ZMod 2)) K)
    have hPK_ne : PK ≠ 0 := by
      intro h0
      apply hP_ne
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      have hn := congrArg (fun q => q.coeff n) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      rw [Polynomial.coeff_zero]
      exact IsFractionRing.injective (Polynomial (ZMod 2)) K (by rw [hn, map_zero])
    have hPK_deg : PK.natDegree ≤ 2 := le_trans Polynomial.natDegree_map_le hP_deg
    let xL : L := algebraMap (FormalSeries (ZMod 2)) L baumSweetSeries
    have hPK_aeval : Polynomial.aeval xL PK = 0 := by
      rw [algebraMap_series_eval P baumSweetSeries, hP_zero, map_zero]
    have hQ_aeval : Polynomial.aeval xL Q = 0 := by
      dsimp only [Q, xK, xL]
      rw [map_add, map_add, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one]
      have hmap : algebraMap K L (algebraMap (Polynomial (ZMod 2)) K Polynomial.X) =
          algebraMap (FormalSeries (ZMod 2)) L seriesX := by
        change polyFracToSeriesFrac (algebraMap (Polynomial (ZMod 2)) K Polynomial.X) = _
        rw [polyFracToSeriesFrac_algebraMap, (polyToSeries_spec (R := ZMod 2)).right.left]
      rw [hmap, ← map_pow, ← map_mul, ← map_one (algebraMap (FormalSeries (ZMod 2)) L),
        ← map_add, ← map_add, hcubic, map_zero]
    let G := EuclideanDomain.gcd Q PK
    have hG_aeval : Polynomial.aeval xL G = 0 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab Q PK
      change G = Q * EuclideanDomain.gcdA Q PK + PK * EuclideanDomain.gcdB Q PK at hbez
      rw [hbez, map_add, map_mul, map_mul, hQ_aeval, hPK_aeval, zero_mul, zero_mul, add_zero]
    obtain ⟨H, hGH⟩ := EuclideanDomain.gcd_dvd_left Q PK
    rcases hQ_irred.isUnit_or_isUnit hGH with hG_unit | hH_unit
    · have hG_ne : G ≠ 0 := hG_unit.ne_zero
      have hG0 : G.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hG_unit
      have hGC : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG0
      have hc0 : G.coeff 0 ≠ 0 := fun h => hG_ne (by rw [hGC, h, map_zero])
      rw [hGC, Polynomial.aeval_C] at hG_aeval
      exact hc0 ((algebraMap K L).injective (by rw [hG_aeval, map_zero]))
    · have hQ_dvd_PK : Q ∣ PK := by
        obtain ⟨W, hW⟩ := EuclideanDomain.gcd_dvd_right Q PK
        rcases hH_unit.exists_right_inv with ⟨Hi, hHi⟩
        refine ⟨Hi * W, ?_⟩
        calc PK = G * W := hW
          _ = G * (H * Hi) * W := by rw [hHi, mul_one]
          _ = (G * H) * (Hi * W) := by ring
          _ = Q * (Hi * W) := by rw [hGH]
      have hdeg_le : Q.natDegree ≤ PK.natDegree := Polynomial.natDegree_le_of_dvd hQ_dvd_PK hPK_ne
      omega
  have hnot_rat : ¬ IsRationalSeries baumSweetSeries := by
    rintro ⟨A, B, hB_ne, hBA⟩
    let P : Polynomial (Polynomial (ZMod 2)) := Polynomial.C B * Polynomial.X - Polynomial.C A
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
        sub_zero, Polynomial.coeff_zero] at h1
      exact hB_ne h1
    have hP_deg : P.natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
      · rw [Polynomial.natDegree_C]; omega
    have hP_zero : evalSeriesPoly P baumSweetSeries = 0 := by
      dsimp only [evalSeriesPoly, P]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        Polynomial.eval₂_C, hBA, sub_self]
    exact hnot_deg2 P hP_ne hP_deg hP_zero
  exact ⟨hbs0, hrec, hcubic, hore, halg, hauto, hnot_rat, hnot_deg2⟩

/-- Computable Boolean predicate recognizing exact powers of two `n = 2^k` (`k ≥ 0`). -/
@[expose] def isPowTwo (n : ℕ) : Bool :=
  decide (n ≠ 0 ∧ 2 ^ Nat.log2 n = n)

private theorem log2_two_pow (m : ℕ) : Nat.log2 (2 ^ m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hge : 2 ≤ 2 ^ (m + 1) := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']
      omega
    rw [Nat.log2_eq_iff (by omega)]
    rw [pow_succ']
    constructor
    · exact Nat.le_refl _
    · have h1 : 0 < 2 ^ m := pow_pos (by omega) m
      omega

private theorem isPowTwo_spec (n : ℕ) : isPowTwo n = true ↔ ∃ k : ℕ, n = 2 ^ k := by
  dsimp only [isPowTwo]
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨Nat.log2 n, h.symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨by have := pow_pos (a := (2 : ℕ)) (by omega) k; omega, ?_⟩
    rw [log2_two_pow]

/-- Fredholm series `∑_{k ≥ 0} X^(2^k)` over any commutative ring `R`. -/
@[expose] def fredholmSeries (R : Type u) [CommRing R] : FormalSeries R :=
  ⟨fun n => if isPowTwo n then 1 else 0⟩

/-- Computable Boolean predicate recognizing doubly-exponential powers `n = 2^(2^k)` (`k ≥ 0`). -/
@[expose] def isDoubleExpTwo (n : ℕ) : Bool :=
  isPowTwo n && isPowTwo (Nat.log2 n)

/-- Doubly-exponential lacunary series `∑_{k ≥ 0} X^(2^(2^k))` over `ZMod 2`. -/
@[expose] def doubleExpSeries : FormalSeries (ZMod 2) :=
  ⟨fun n => if isDoubleExpTwo n then 1 else 0⟩

/-- Computable Boolean predicate recognizing perfect squares `n = m^2`. -/
@[expose] def isNatSquare (n : ℕ) : Bool :=
  (List.range (n + 1)).any (fun m => m ^ 2 == n)

/-- Characteristic-two squares series `∑_{m ≥ 0} X^(m^2)` over `ZMod 2`. -/
@[expose] def squaresSeries : FormalSeries (ZMod 2) :=
  ⟨fun n => if isNatSquare n then 1 else 0⟩

private def mapSeries {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) :
    FormalSeries R →+* FormalSeries S where
  toFun f := ⟨fun n => φ (f.coeff n)⟩
  map_one' := by
    ext n
    change φ (if n = 0 then 1 else 0) = if n = 0 then 1 else 0
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, map_one]
    · simp only [hn, ↓reduceIte, map_zero]
  map_mul' f g := by
    ext n
    change φ (∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)) =
      ∑ i ∈ Finset.range (n + 1), φ (f.coeff i) * φ (g.coeff (n - i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul φ _ _
  map_zero' := by ext n; exact map_zero φ
  map_add' f g := by ext n; exact map_add φ _ _

private theorem mapSeries_evalSeriesPoly {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : Polynomial (Polynomial R)) (f : FormalSeries R) :
    mapSeries φ (evalSeriesPoly P f) =
      evalSeriesPoly (P.map (Polynomial.mapRingHom φ)) (mapSeries φ f) := by
  dsimp only [evalSeriesPoly]
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
  have hcomp : (mapSeries φ).comp polyToSeries = polyToSeries.comp (Polynomial.mapRingHom φ) := by
    refine RingHom.ext fun p => FormalSeries.ext (funext fun n => ?_)
    change φ (p.coeff n) = (p.map φ).coeff n
    rw [Polynomial.coeff_map]
  rw [hcomp]

private theorem two_pow_lte_three (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℕ, ¬ 3 ∣ u ∧ 2 ^ (2 * 3 ^ (k - 1)) = 1 + u * 3 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨1, by omega, by norm_num⟩
    | succ m' =>
      obtain ⟨u, hu, heq⟩ := ih (Nat.succ_pos m')
      let a := 3 ^ (m' + 1)
      have ha3 : 3 ∣ a := dvd_pow_self 3 (Nat.succ_ne_zero m')
      have hpow_eq : 2 ^ (2 * 3 ^ (m' + 1)) = (2 ^ (2 * 3 ^ m')) ^ 3 := by
        rw [← pow_mul]
        congr 1
        rw [pow_succ]
        ring
      have hcube : (1 + u * a) ^ 3 = 1 + (u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) * 3 ^ (m' + 2) := by
        have h3a : 3 * a = 3 ^ (m' + 2) := by
          dsimp only [a]
          exact (pow_succ' 3 (m' + 1)).symm
        have ha2_div : (a ^ 2 / 3) * 3 = a ^ 2 :=
          Nat.div_mul_cancel (dvd_trans ha3 (dvd_pow_self a (by norm_num : 2 ≠ 0)))
        calc (1 + u * a) ^ 3
            = 1 + u * (3 * a) + u ^ 2 * a * (3 * a) + u ^ 3 * (a ^ 2 * a) := by ring
          _ = 1 + u * (3 * a) + u ^ 2 * a * (3 * a) + u ^ 3 * ((a ^ 2 / 3) * 3 * a) := by
              rw [ha2_div]
          _ = 1 + (u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) * (3 * a) := by ring
          _ = 1 + (u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) * 3 ^ (m' + 2) := by rw [h3a]
      let u' := u + u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)
      have h3_div_a2 : 3 ∣ a ^ 2 / 3 := by
        rcases ha3 with ⟨c, hc⟩
        refine ⟨c ^ 2, ?_⟩
        rw [hc]
        have h1 : (3 * c) ^ 2 = 3 * (3 * c ^ 2) := by ring
        rw [h1, Nat.mul_div_right _ (by omega)]
      have hu' : ¬ 3 ∣ u' := by
        intro hdvd
        apply hu
        have hrest : 3 ∣ u ^ 2 * a + u ^ 3 * (a ^ 2 / 3) :=
          dvd_add (dvd_mul_of_dvd_right ha3 _) (dvd_mul_of_dvd_right h3_div_a2 _)
        have hsub : u' = u + (u ^ 2 * a + u ^ 3 * (a ^ 2 / 3)) := by dsimp only [u']; ring
        rw [hsub] at hdvd
        exact (Nat.dvd_add_left hrest).mp hdvd
      refine ⟨u', hu', ?_⟩
      change 2 ^ (2 * 3 ^ (m' + 1)) = 1 + u' * 3 ^ (m' + 2)
      rw [hpow_eq, show 2 ^ (2 * 3 ^ m') = 1 + u * a from heq, hcube]

private theorem two_pow_mod_three_pow_dvd (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, 2 ^ m % 3 ^ k = 1 → 2 * 3 ^ (k - 1) ∣ m := by
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      intro m hm
      simp only [Nat.sub_self, pow_zero, mul_one] at hm ⊢
      by_contra hodd
      have hmod2 : m % 2 = 1 := by omega
      have hpow : 2 ^ m % 3 = 2 := by
        have hm_eq : m = 2 * (m / 2) + 1 := by omega
        rw [hm_eq, pow_succ, pow_mul]
        have h4 : (2 ^ 2) ^ (m / 2) % 3 = 1 := by
          rw [Nat.pow_mod]
          norm_num
        rw [Nat.mul_mod, h4]
      omega
    | succ j' =>
      intro m hm
      have hdiv_step : 3 ^ (j' + 1) ∣ 3 ^ (j' + 2) := pow_dvd_pow 3 (by omega)
      have hm_prev : 2 ^ m % 3 ^ (j' + 1) = 1 := by
        have h1 : 2 ^ m % 3 ^ (j' + 1) = (2 ^ m % 3 ^ (j' + 2)) % 3 ^ (j' + 1) :=
          (Nat.mod_mod_of_dvd (2 ^ m) hdiv_step).symm
        rw [h1, hm, Nat.mod_eq_of_lt (by
          have : 3 ^ 1 ≤ 3 ^ (j' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega)]
      obtain ⟨c, hc⟩ := ih (Nat.succ_pos j') m hm_prev
      simp only [Nat.add_sub_cancel] at hc
      obtain ⟨u, hu, heq⟩ := two_pow_lte_three (j' + 1) (Nat.succ_pos j')
      simp only [Nat.add_sub_cancel] at heq
      have hlin : ∀ t : ℕ, (1 + u * 3 ^ (j' + 1)) ^ t % 3 ^ (j' + 2) =
          (1 + t * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) := by
        intro t
        induction t with
        | zero => simp only [pow_zero, zero_mul, add_zero]
        | succ t iht =>
          rw [pow_succ, Nat.mul_mod, iht, ← Nat.mul_mod]
          have hexp : (1 + t * u * 3 ^ (j' + 1)) * (1 + u * 3 ^ (j' + 1)) =
              1 + (t + 1) * u * 3 ^ (j' + 1) + t * u ^ 2 * (3 ^ (j' + 1)) ^ 2 := by ring
          have hdvd2 : 3 ^ (j' + 2) ∣ t * u ^ 2 * (3 ^ (j' + 1)) ^ 2 := by
            refine dvd_mul_of_dvd_right ?_ _
            rw [← pow_mul]
            exact pow_dvd_pow 3 (by omega)
          rw [hexp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd2, add_zero, Nat.mod_mod]
      have hm_mod : (1 + c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) = 1 := by
        rw [← hlin c, ← heq, ← pow_mul, ← hc, hm]
      have h3_dvd_cu : 3 ^ (j' + 2) ∣ c * u * 3 ^ (j' + 1) := by
        have hlt : 1 < 3 ^ (j' + 2) := by
          have : 3 ^ 1 ≤ 3 ^ (j' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hmod0 : (c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) = 0 := by
          have h1 := hm_mod
          rw [Nat.add_mod, Nat.mod_eq_of_lt hlt] at h1
          have hlt2 := Nat.mod_lt (c * u * 3 ^ (j' + 1)) (by omega : 0 < 3 ^ (j' + 2))
          by_cases hz : (c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) = 0
          · exact hz
          · have hsum_lt : 1 + (c * u * 3 ^ (j' + 1)) % 3 ^ (j' + 2) ≤ 3 ^ (j' + 2) := by omega
            rcases lt_or_eq_of_le hsum_lt with hlt3 | heq3
            · rw [Nat.mod_eq_of_lt hlt3] at h1; omega
            · rw [heq3, Nat.mod_self] at h1; omega
        exact Nat.dvd_of_mod_eq_zero hmod0
      have h3_dvd : 3 ∣ c * u := by
        rcases h3_dvd_cu with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have hpos : 0 < 3 ^ (j' + 1) := pow_pos (by omega) (j' + 1)
        have hmul : c * u * 3 ^ (j' + 1) = (3 * w) * 3 ^ (j' + 1) := by
          rw [hw, pow_succ']
          ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have h3c : 3 ∣ c := (Nat.prime_three.dvd_mul.mp h3_dvd).resolve_right hu
      rcases h3c with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      change m = 2 * 3 ^ (j' + 1) * d
      rw [hc, hd, pow_succ]
      ring

private theorem strip_factor_three :
    ∀ (n : ℕ) (Q : Polynomial (Polynomial ℤ)) (j0 i0 : ℕ),
      ((Q.coeff j0).coeff i0).natAbs = n →
      (Q.coeff j0).coeff i0 ≠ 0 →
      evalSeriesPoly Q (fredholmSeries ℤ) = 0 →
      ∃ Q' : Polynomial (Polynomial ℤ),
        (∃ j i : ℕ, ¬ (3 : ℤ) ∣ (Q'.coeff j).coeff i) ∧
        evalSeriesPoly Q' (fredholmSeries ℤ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q j0 i0 habs hc_ne hQ0
    by_cases hnot : ∃ j i : ℕ, ¬ (3 : ℤ) ∣ (Q.coeff j).coeff i
    · exact ⟨Q, hnot, hQ0⟩
    · push Not at hnot
      let div3Poly : Polynomial ℤ → Polynomial ℤ := fun p =>
        ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (p.coeff i / 3)
      have hdiv3_mul : ∀ p : Polynomial ℤ, (∀ i, (3 : ℤ) ∣ p.coeff i) →
          Polynomial.C (3 : ℤ) * div3Poly p = p := by
        intro p hp
        ext i
        rw [Polynomial.coeff_C_mul]
        dsimp only [div3Poly]
        rw [Polynomial.finsetSum_coeff]
        by_cases hi : i ≤ p.natDegree
        · rw [Finset.sum_eq_single i]
          · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
            exact Int.mul_ediv_cancel' (hp i)
          · intro m _ hm
            simp only [Polynomial.coeff_monomial_apply, hm, ↓reduceIte]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
        · have hzero : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero]
          have hsum0 : ∑ m ∈ Finset.range (p.natDegree + 1),
              (Polynomial.monomial m (p.coeff m / 3)).coeff i = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hml : m ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hne : m ≠ i := by omega
            simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]
          rw [hsum0, mul_zero]
      let Q1 : Polynomial (Polynomial ℤ) :=
        ∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial j (div3Poly (Q.coeff j))
      have hQ_eq : Polynomial.C (Polynomial.C (3 : ℤ)) * Q1 = Q := by
        ext j i
        rw [Polynomial.coeff_C_mul]
        dsimp only [Q1]
        rw [Polynomial.finsetSum_coeff]
        by_cases hj : j ≤ Q.natDegree
        · rw [Finset.sum_eq_single j]
          · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
            exact congrArg (fun p => p.coeff i) (hdiv3_mul (Q.coeff j) (hnot j))
          · intro m _ hm
            simp only [Polynomial.coeff_monomial_apply, hm, ↓reduceIte]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
        · have hzero : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, Polynomial.coeff_zero]
          have hsum0 : ∑ m ∈ Finset.range (Q.natDegree + 1),
              (Polynomial.monomial m (div3Poly (Q.coeff m))).coeff j = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hml : m ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hne : m ≠ j := by omega
            simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]
          rw [hsum0, mul_zero, Polynomial.coeff_zero]
      have hQ1_eval : evalSeriesPoly Q1 (fredholmSeries ℤ) = 0 := by
        have h1 :
            polyToSeries (Polynomial.C (3 : ℤ)) * evalSeriesPoly Q1 (fredholmSeries ℤ) = 0 := by
          have h2 := congrArg (fun R => evalSeriesPoly R (fredholmSeries ℤ)) hQ_eq
          dsimp only [evalSeriesPoly] at h2 hQ0 ⊢
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C] at h2
          rw [h2, hQ0]
        have h3_ne : polyToSeries (Polynomial.C (3 : ℤ)) ≠ 0 := by
          intro h0
          have hc := congrArg (fun s => s.coeff 0) h0
          change (Polynomial.C (3 : ℤ)).coeff 0 = 0 at hc
          rw [Polynomial.coeff_C_zero] at hc
          omega
        exact (mul_eq_zero.mp h1).resolve_left h3_ne
      have hc1_eq : (Q1.coeff j0).coeff i0 = (Q.coeff j0).coeff i0 / 3 := by
        have h3mul : 3 * (Q1.coeff j0).coeff i0 = (Q.coeff j0).coeff i0 := by
          have h1 := congrArg (fun R => (R.coeff j0).coeff i0) hQ_eq
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at h1
          exact h1
        omega
      have hc1_ne : (Q1.coeff j0).coeff i0 ≠ 0 := by
        have hd3 := hnot j0 i0
        rcases hd3 with ⟨w, hw⟩
        rw [hc1_eq, hw, Int.mul_ediv_cancel_left _ (by omega)]
        intro hw0
        rw [hw0, mul_zero] at hw
        exact hc_ne hw
      have habs_lt : ((Q1.coeff j0).coeff i0).natAbs < n := by
        rw [← habs, hc1_eq]
        have hd3 := hnot j0 i0
        rcases hd3 with ⟨w, hw⟩
        rw [hw, Int.mul_ediv_cancel_left _ (by omega)]
        have hw_ne : w ≠ 0 := fun hw0 => hc_ne (by rw [hw, hw0, mul_zero])
        have hw_pos : 0 < w.natAbs := Int.natAbs_pos.mpr hw_ne
        rw [Int.natAbs_mul]
        have h3abs : (3 : ℤ).natAbs = 3 := rfl
        rw [h3abs]
        omega
      exact ih ((Q1.coeff j0).coeff i0).natAbs habs_lt Q1 j0 i0 rfl hc1_ne hQ1_eval

private theorem two_pow_dvd_consec_even {k a b : ℕ} (hk : 1 ≤ k) (ha : 2 ∣ a) (hb : 2 ∣ b)
    (hdiff : a + 2 = b) (hdvd : 2 ^ (k + 1) ∣ a * b) :
    2 ^ k ∣ a ∨ 2 ^ k ∣ b := by
  rcases ha with ⟨a', rfl⟩
  rcases hb with ⟨b', rfl⟩
  have hdvd' : 2 ^ (k - 1) ∣ a' * b' := by
    rcases hdvd with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hpow : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have : k + 1 = 2 + (k - 1) := by omega
      rw [this, pow_add]
      norm_num
    have hmul : 4 * (a' * b') = 4 * (2 ^ (k - 1) * w) := by
      calc 4 * (a' * b') = 2 * a' * (2 * b') := by ring
        _ = 2 ^ (k + 1) * w := hw
        _ = 4 * (2 ^ (k - 1) * w) := by rw [hpow]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4) hmul
  have hside : ∀ x y : ℕ, 2 ^ (k - 1) ∣ x * y → x % 2 = 1 → 2 ^ k ∣ 2 * y := by
    intro x y hxy hodd
    have hcop : Nat.Coprime (2 ^ (k - 1)) x :=
      Nat.Coprime.pow_left (k - 1) (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
    rcases hcop.dvd_of_dvd_mul_left hxy with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = 1 + (k - 1) := by omega
      conv_lhs => rw [this]
      rw [pow_add, pow_one]
    rw [hw, hpow]
    ring
  by_cases ha_odd : a' % 2 = 1
  · exact Or.inr (hside a' b' hdvd' ha_odd)
  · have hb_odd : b' % 2 = 1 := by omega
    exact Or.inl (hside b' a' (by rw [mul_comm]; exact hdvd') hb_odd)

private theorem not_isAlgebraicSeries_of_infinite_qKernel_witness {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} {n0 : ℕ} (g : ℕ → (ℕ → F)) (N : ℕ → ℕ)
    (hmem : ∀ k : ℕ, g k ∈ seriesQKernel (Fintype.card F) f)
    (hN_ge : ∀ k : ℕ, n0 ≤ N k)
    (hN_strict : StrictMono N)
    (hone : ∀ k : ℕ, g k (N k) = 1)
    (hzero : ∀ k n : ℕ, n0 ≤ n → n < N k → g k n = 0) :
    ¬ IsAlgebraicSeries f := by
  intro halg
  have hfin : (seriesQKernel (Fintype.card F) f).Finite :=
    ((christol_four_way_algebraic_iff f).left.trans
      (christol_four_way_algebraic_iff f).right.left).mp halg
  have hinj : Function.Injective g := by
    intro k1 k2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hone k1
      have h0 := hzero k2 (N k1) (hN_ge k1) (hN_strict hlt)
      rw [heq] at h1
      rw [h1] at h0
      exact one_ne_zero h0
    · have h1 := hone k2
      have h0 := hzero k1 (N k2) (hN_ge k2) (hN_strict hgt)
      rw [heq] at h0
      rw [h1] at h0
      exact one_ne_zero h0
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

/-- Exact specification of `isPowTwo`, `isDoubleExpTwo`, and `isNatSquare`, paired with the
characteristic chasm for the Fredholm series (`S^2 + S + X = 0` algebraic and non-rational over
`ZMod 2`, yet transcendental over BOTH `(ZMod 3)[X]` and `ℚ[X]` via Christol's `3`-kernel!) and
Christol transcendence of `doubleExpSeries` and `squaresSeries` over `(ZMod 2)[X]`. -/
theorem fredholm_chasm_and_transcendental_gallery :
    (∀ n : ℕ, isPowTwo n = true ↔ ∃ k : ℕ, n = 2 ^ k) ∧
    (∀ n : ℕ, isDoubleExpTwo n = true ↔ ∃ k : ℕ, n = 2 ^ (2 ^ k)) ∧
    (∀ n : ℕ, isNatSquare n = true ↔ ∃ m : ℕ, n = m ^ 2) ∧
    (fredholmSeries (ZMod 2)) ^ 2 + fredholmSeries (ZMod 2) + seriesX = 0 ∧
    IsAlgebraicSeries (fredholmSeries (ZMod 2)) ∧
    ¬ IsRationalSeries (fredholmSeries (ZMod 2)) ∧
    ¬ IsAlgebraicSeries (fredholmSeries (ZMod 3)) ∧
    ¬ IsAlgebraicSeries (fredholmSeries ℚ) ∧
    ¬ IsAlgebraicSeries doubleExpSeries ∧
    ¬ IsAlgebraicSeries squaresSeries := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hde_spec : ∀ n : ℕ, isDoubleExpTwo n = true ↔ ∃ k : ℕ, n = 2 ^ (2 ^ k) := by
    intro n
    dsimp only [isDoubleExpTwo]
    rw [Bool.and_eq_true, isPowTwo_spec, isPowTwo_spec]
    constructor
    · rintro ⟨⟨m, rfl⟩, ⟨k, hk⟩⟩
      rw [log2_two_pow] at hk
      exact ⟨k, by rw [hk]⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨2 ^ k, rfl⟩, ⟨k, ?_⟩⟩
      rw [log2_two_pow]
  have hsq_spec : ∀ n : ℕ, isNatSquare n = true ↔ ∃ m : ℕ, n = m ^ 2 := by
    intro n
    dsimp only [isNatSquare]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨m, _, hm⟩
      exact ⟨m, (beq_iff_eq.mp hm).symm⟩
    · rintro ⟨m, rfl⟩
      refine ⟨m, List.mem_range.mpr (by nlinarith), beq_iff_eq.mpr rfl⟩
  have hfred_eq : (fredholmSeries (ZMod 2)) ^ 2 + fredholmSeries (ZMod 2) + seriesX = 0 := by
    have hsq : (fredholmSeries (ZMod 2)) ^ 2 = seriesDilate 2 (fredholmSeries (ZMod 2)) := by
      simpa only [ZMod.card, pow_one] using
        formalSeries_pow_card_pow_eq_dilate (fredholmSeries (ZMod 2)) 1
    rw [hsq]
    ext n
    rw [formalSeries_coeff_add, formalSeries_coeff_add, formalSeries_coeff_zero]
    dsimp only [seriesDilate, fredholmSeries, seriesX]
    match n with
    | 0 =>
      simp only [dvd_zero, ↓reduceIte, Nat.zero_div, show isPowTwo 0 = false from rfl,
        Bool.false_eq_true, Nat.zero_ne_one, add_zero]
    | 1 =>
      have hnd : ¬ 2 ∣ 1 := by omega
      simp only [hnd, ↓reduceIte, show isPowTwo 1 = true from rfl, zero_add]
      rfl
    | m + 2 =>
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, add_zero]
      have hiff : (2 ∣ m + 2 ∧ isPowTwo ((m + 2) / 2) = true) ↔ isPowTwo (m + 2) = true := by
        rw [isPowTwo_spec, isPowTwo_spec]
        constructor
        · rintro ⟨⟨t, ht⟩, ⟨k, hk⟩⟩
          rw [ht, Nat.mul_div_right t (by omega)] at hk
          exact ⟨k + 1, by rw [pow_succ', ht, hk]⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp only [pow_zero] at hk; omega
          | succ k' =>
            rw [pow_succ'] at hk
            refine ⟨⟨2 ^ k', hk⟩, ⟨k', ?_⟩⟩
            rw [hk, Nat.mul_div_right _ (by omega)]
      by_cases h1 : isPowTwo (m + 2) = true
      · obtain ⟨hd, h2⟩ := hiff.mpr h1
        simp only [hd, h1, h2, ↓reduceIte]
        rfl
      · have hnot : ¬ (2 ∣ m + 2 ∧ isPowTwo ((m + 2) / 2) = true) := fun h => h1 (hiff.mp h)
        by_cases hd : 2 ∣ m + 2
        · have h2 : isPowTwo ((m + 2) / 2) = false := by
            cases hval : isPowTwo ((m + 2) / 2)
            · rfl
            · exact False.elim (hnot ⟨hd, hval⟩)
          simp only [hd, h1, h2, Bool.false_eq_true, ↓reduceIte, add_zero]
        · simp only [hd, h1, Bool.false_eq_true, ↓reduceIte, zero_add]
  have hfred_alg : IsAlgebraicSeries (fredholmSeries (ZMod 2)) := by
    let P : Polynomial (Polynomial (ZMod 2)) :=
      Polynomial.X ^ 2 + Polynomial.X + Polynomial.C Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have h2 := congrArg (fun q => q.coeff 2) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte,
        show (1 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega, add_zero] at h2
      exact one_ne_zero h2
    refine ⟨P, hP_ne, ?_⟩
    dsimp only [evalSeriesPoly, P]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, (polyToSeries_spec (R := ZMod 2)).right.left]
    exact hfred_eq
  have hfred_not_rat : ¬ IsRationalSeries (fredholmSeries (ZMod 2)) := by
    rintro ⟨A, C, hC_ne, hCA⟩
    have hpoly0 : A ^ 2 + A * C + Polynomial.X * C ^ 2 = 0 := by
      apply (polyToSeries_spec (R := ZMod 2)).right.right
      rw [map_zero, map_add, map_add, map_pow, map_mul, map_mul, map_pow,
        (polyToSeries_spec (R := ZMod 2)).right.left, ← hCA]
      have hfac :
          (polyToSeries C * fredholmSeries (ZMod 2)) ^ 2 +
              polyToSeries C * fredholmSeries (ZMod 2) * polyToSeries C +
              seriesX * polyToSeries C ^ 2 =
            polyToSeries C ^ 2 *
              ((fredholmSeries (ZMod 2)) ^ 2 + fredholmSeries (ZMod 2) + seriesX) := by ring
      rw [hfac, hfred_eq, mul_zero]
    by_cases hA : A = 0
    · subst hA
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, zero_add] at hpoly0
      exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hC_ne) hpoly0
    · have hdegA2 : (A ^ 2).natDegree = 2 * A.natDegree := by
        rw [sq, Polynomial.natDegree_mul hA hA]; omega
      have hdegAC : (A * C).natDegree = A.natDegree + C.natDegree :=
        Polynomial.natDegree_mul hA hC_ne
      have hdegXC2 : (Polynomial.X * C ^ 2).natDegree = 1 + 2 * C.natDegree := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hC_ne),
          Polynomial.natDegree_X, sq, Polynomial.natDegree_mul hC_ne hC_ne]
        omega
      by_cases hle : A.natDegree ≤ C.natDegree
      · have hlt : (A ^ 2 + A * C).natDegree < (Polynomial.X * C ^ 2).natDegree := by
          have h1 : (A ^ 2 + A * C).natDegree ≤ max (A ^ 2).natDegree (A * C).natDegree :=
            Polynomial.natDegree_add_le _ _
          omega
        have hdeg_sum : (A ^ 2 + A * C + Polynomial.X * C ^ 2).natDegree =
            (Polynomial.X * C ^ 2).natDegree :=
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
        rw [hpoly0, Polynomial.natDegree_zero, hdegXC2] at hdeg_sum
        omega
      · have hlt : (A * C + Polynomial.X * C ^ 2).natDegree < (A ^ 2).natDegree := by
          have h1 : (A * C + Polynomial.X * C ^ 2).natDegree ≤
              max (A * C).natDegree (Polynomial.X * C ^ 2).natDegree :=
            Polynomial.natDegree_add_le _ _
          omega
        have hrearr : A ^ 2 + A * C + Polynomial.X * C ^ 2 =
            A ^ 2 + (A * C + Polynomial.X * C ^ 2) := add_assoc _ _ _
        have hdeg_sum : (A ^ 2 + (A * C + Polynomial.X * C ^ 2)).natDegree = (A ^ 2).natDegree :=
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
        rw [← hrearr, hpoly0, Polynomial.natDegree_zero, hdegA2] at hdeg_sum
        omega
  have hfred3_not_alg : ¬ IsAlgebraicSeries (fredholmSeries (ZMod 3)) := by
    let g : ℕ → (ℕ → ZMod 3) := fun k n => (fredholmSeries (ZMod 3)).coeff (3 ^ (k + 1) * n + 1)
    let N : ℕ → ℕ := fun k => (2 ^ (2 * 3 ^ k) - 1) / 3 ^ (k + 1)
    have hg_mem :
        ∀ k : ℕ, g k ∈ seriesQKernel (Fintype.card (ZMod 3)) (fredholmSeries (ZMod 3)) := by
      intro k
      rw [ZMod.card]
      refine ⟨k + 1, 1, ?_, rfl⟩
      have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hN_spec : ∀ k : ℕ, 1 ≤ N k ∧ 3 ^ (k + 1) * N k + 1 = 2 ^ (2 * 3 ^ k) := by
      intro k
      obtain ⟨u, hu, heq⟩ := two_pow_lte_three (k + 1) (Nat.succ_pos k)
      have hu_pos : 1 ≤ u := by
        by_contra h0
        have hu0 : u = 0 := by omega
        exact hu (by rw [hu0]; exact dvd_zero 3)
      have hN_eq : N k = u := by
        dsimp only [N]
        have hsub : 2 ^ (2 * 3 ^ k) - 1 = u * 3 ^ (k + 1) := by
          have h1 : 2 ^ (2 * 3 ^ ((k + 1) - 1)) = 1 + u * 3 ^ (k + 1) := heq
          simp only [Nat.add_sub_cancel] at h1
          omega
        rw [hsub, Nat.mul_div_cancel u (pow_pos (by omega) (k + 1))]
      rw [hN_eq]
      refine ⟨hu_pos, ?_⟩
      have h1 : 2 ^ (2 * 3 ^ ((k + 1) - 1)) = 1 + u * 3 ^ (k + 1) := heq
      simp only [Nat.add_sub_cancel] at h1
      linarith
    have hg_one : ∀ k : ℕ, g k (N k) = 1 := by
      intro k
      dsimp only [g, fredholmSeries]
      rw [(hN_spec k).right]
      have hpt : isPowTwo (2 ^ (2 * 3 ^ k)) = true := (isPowTwo_spec _).mpr ⟨2 * 3 ^ k, rfl⟩
      simp only [hpt, ↓reduceIte]
    have hg_zero : ∀ k n : ℕ, 1 ≤ n → n < N k → g k n = 0 := by
      intro k n hn1 hnlt
      dsimp only [g, fredholmSeries]
      have hnot : isPowTwo (3 ^ (k + 1) * n + 1) = false := by
        cases hval : isPowTwo (3 ^ (k + 1) * n + 1)
        · rfl
        · exfalso
          obtain ⟨m, hm⟩ := (isPowTwo_spec _).mp hval
          have hmod : 2 ^ m % 3 ^ (k + 1) = 1 := by
            rw [← hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
              have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega)]
          have hdvd : 2 * 3 ^ k ∣ m := by
            have := two_pow_mod_three_pow_dvd (k + 1) (Nat.succ_pos k) m hmod
            simpa only [Nat.add_sub_cancel] using this
          have hm_pos : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, pow_zero] at hm
            have : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by omega)
            nlinarith
          have hm_ge : 2 * 3 ^ k ≤ m := Nat.le_of_dvd hm_pos hdvd
          have hpow_le : 2 ^ (2 * 3 ^ k) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_ge
          rw [← (hN_spec k).right, ← hm] at hpow_le
          have hpos : 0 < 3 ^ (k + 1) := pow_pos (by omega) (k + 1)
          nlinarith
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hN_strict : StrictMono N := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      have h1 := (hN_spec k).right
      have h2 := (hN_spec (k + 1)).right
      have hpos : 1 ≤ N k := (hN_spec k).left
      have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul]; congr 1; rw [pow_succ]; ring
      have h3k_pos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by omega)
      have hcub : 3 ^ (k + 2) * N (k + 1) + 1 = (3 ^ (k + 1) * N k + 1) ^ 3 := by
        rw [h2, hpow, ← h1]
      have h3_step : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
      rw [h3_step] at hcub
      set a := 3 ^ (k + 1) * N k
      have ha_pos : 1 ≤ a := Nat.mul_pos h3k_pos hpos
      have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
      rw [hexp] at hcub
      have hgt : 3 * a < 3 * 3 ^ (k + 1) * N (k + 1) := by
        have hsq : 1 ≤ a ^ 2 := by nlinarith
        omega
      dsimp only [a] at hgt
      have hlt_mul : 3 * 3 ^ (k + 1) * N k < 3 * 3 ^ (k + 1) * N (k + 1) := by
        linarith
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
    exact not_isAlgebraicSeries_of_infinite_qKernel_witness (n0 := 1) g N hg_mem
      (fun k => (hN_spec k).left) hN_strict hg_one hg_zero
  have hfredQ_not_alg : ¬ IsAlgebraicSeries (fredholmSeries ℚ) := by
    rintro ⟨P, hP_ne, hPf⟩
    let D : ℕ :=
      ∏ j ∈ Finset.range (P.natDegree + 1),
        ∏ i ∈ Finset.range ((P.coeff j).natDegree + 1), ((P.coeff j).coeff i).den
    have hD_pos : 0 < D := by
      refine Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => ((P.coeff j).coeff i).den_pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
    have hden_dvd : ∀ (j i : ℕ), j ≤ P.natDegree → i ≤ (P.coeff j).natDegree →
        ((P.coeff j).coeff i).den ∣ D := by
      intro j i hj hi
      have h1 : ((P.coeff j).coeff i).den ∣
          ∏ i' ∈ Finset.range ((P.coeff j).natDegree + 1), ((P.coeff j).coeff i').den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      have h2 : (∏ i' ∈ Finset.range ((P.coeff j).natDegree + 1), ((P.coeff j).coeff i').den) ∣ D :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      exact dvd_trans h1 h2
    let liftCoeff : ℕ → ℕ → ℤ := fun j i =>
      ((D / ((P.coeff j).coeff i).den : ℕ) : ℤ) * ((P.coeff j).coeff i).num
    let PZ : Polynomial (Polynomial ℤ) :=
      ∑ j ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial j
          (∑ i ∈ Finset.range ((P.coeff j).natDegree + 1), Polynomial.monomial i (liftCoeff j i))
    have hPZ_map : PZ.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
        Polynomial.C (Polynomial.C (D : ℚ)) * P := by
      ext j i
      rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      change ((PZ.coeff j).coeff i : ℚ) = (D : ℚ) * (P.coeff j).coeff i
      dsimp only [PZ]
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ≤ P.natDegree
      · rw [Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
          rw [Polynomial.finsetSum_coeff]
          by_cases hi : i ≤ (P.coeff j).natDegree
          · rw [Finset.sum_eq_single i]
            · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
              dsimp only [liftCoeff]
              have hdvd := hden_dvd j i hj hi
              have hq := ((P.coeff j).coeff i).mul_den_eq_num
              have hdiv_cast : ((D / ((P.coeff j).coeff i).den : ℕ) : ℚ) *
                  (((P.coeff j).coeff i).den : ℚ) = (D : ℚ) := by
                exact_mod_cast Nat.div_mul_cancel hdvd
              rw [Int.cast_mul, Int.cast_natCast, ← hq]
              calc ((D / ((P.coeff j).coeff i).den : ℕ) : ℚ) *
                    ((P.coeff j).coeff i * (((P.coeff j).coeff i).den : ℚ))
                  = ((D / ((P.coeff j).coeff i).den : ℕ) : ℚ) *
                      (((P.coeff j).coeff i).den : ℚ) * (P.coeff j).coeff i := by ring
                _ = (D : ℚ) * (P.coeff j).coeff i := by rw [hdiv_cast]
            · intro m _ hm
              simp only [Polynomial.coeff_monomial_apply, hm, ↓reduceIte]
            · intro hmem
              exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
          · have hzero : (P.coeff j).coeff i = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hzero, mul_zero]
            have hsum0 : ∑ m ∈ Finset.range ((P.coeff j).natDegree + 1),
                (Polynomial.monomial m (liftCoeff j m)).coeff i = 0 := by
              refine Finset.sum_eq_zero fun m hm => ?_
              have hml : m ≤ (P.coeff j).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              have hne : m ≠ i := by omega
              simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]
            rw [hsum0, Int.cast_zero]
        · intro m _ hm
          simp only [Polynomial.coeff_monomial_apply, hm, ↓reduceIte]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
      · have hzero : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, Polynomial.coeff_zero, mul_zero]
        have hsum0 : ∑ m ∈ Finset.range (P.natDegree + 1),
            (Polynomial.monomial m
              (∑ i' ∈ Finset.range ((P.coeff m).natDegree + 1),
                Polynomial.monomial i' (liftCoeff m i'))).coeff j = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have hml : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hne : m ≠ j := by omega
          simp only [Polynomial.coeff_monomial_apply, hne, ↓reduceIte]
        rw [hsum0, Polynomial.coeff_zero, Int.cast_zero]
    have hPZ_ne : PZ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hPZ_map
      have hC_ne : Polynomial.C (Polynomial.C (D : ℚ)) ≠ 0 := fun hC0 => by
        have h1 := congrArg (fun R => (R.coeff 0).coeff 0) hC0
        simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h1
        exact hD_ne h1
      exact mul_ne_zero hC_ne hP_ne hPZ_map.symm
    have hmap_fredQ : mapSeries (Int.castRingHom ℚ) (fredholmSeries ℤ) = fredholmSeries ℚ := by
      ext n
      dsimp only [mapSeries, fredholmSeries]
      change (Int.castRingHom ℚ) (if isPowTwo n = true then 1 else 0) = _
      split_ifs <;> simp only [map_one, map_zero]
    have hPZ_eval : evalSeriesPoly PZ (fredholmSeries ℤ) = 0 := by
      ext n
      apply Int.cast_injective (α := ℚ)
      rw [formalSeries_coeff_zero, Int.cast_zero]
      have h1 := congrArg (fun s => s.coeff n)
        (mapSeries_evalSeriesPoly (Int.castRingHom ℚ) PZ (fredholmSeries ℤ))
      rw [hPZ_map, hmap_fredQ] at h1
      change ((evalSeriesPoly PZ (fredholmSeries ℤ)).coeff n : ℚ) =
        (evalSeriesPoly (Polynomial.C (Polynomial.C (D : ℚ)) * P) (fredholmSeries ℚ)).coeff n
        at h1
      rw [h1]
      dsimp only [evalSeriesPoly] at hPf ⊢
      rw [Polynomial.eval₂_mul, hPf, mul_zero, formalSeries_coeff_zero]
    have hex_nz : ∃ j0 i0 : ℕ, (PZ.coeff j0).coeff i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hPZ_ne (AddMonoidAlgebra.ext (Finsupp.ext fun j =>
        AddMonoidAlgebra.ext (Finsupp.ext fun i => hall j i)))
    rcases hex_nz with ⟨j0, i0, hc_ne⟩
    obtain ⟨Q', ⟨j1, i1, hndvd3⟩, hQ'_eval⟩ :=
      strip_factor_three ((PZ.coeff j0).coeff i0).natAbs PZ j0 i0 rfl hc_ne hPZ_eval
    let P3 : Polynomial (Polynomial (ZMod 3)) :=
      Q'.map (Polynomial.mapRingHom (Int.castRingHom (ZMod 3)))
    have hP3_ne : P3 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun R => (R.coeff j1).coeff i1) h0
      rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        Polynomial.coeff_zero, Polynomial.coeff_zero] at h1
      change (((Q'.coeff j1).coeff i1 : ℤ) : ZMod 3) = 0 at h1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      exact hndvd3 h1
    have hmap_fred3 :
        mapSeries (Int.castRingHom (ZMod 3)) (fredholmSeries ℤ) = fredholmSeries (ZMod 3) := by
      ext n
      dsimp only [mapSeries, fredholmSeries]
      change (Int.castRingHom (ZMod 3)) (if isPowTwo n = true then 1 else 0) = _
      split_ifs <;> simp only [map_one, map_zero]
    have hP3_eval : evalSeriesPoly P3 (fredholmSeries (ZMod 3)) = 0 := by
      have h1 := mapSeries_evalSeriesPoly (Int.castRingHom (ZMod 3)) Q' (fredholmSeries ℤ)
      rw [hQ'_eval, map_zero, hmap_fred3] at h1
      exact h1.symm
    exact hfred3_not_alg ⟨P3, hP3_ne, hP3_eval⟩
  have hde_not_alg : ¬ IsAlgebraicSeries doubleExpSeries := by
    let h : ℕ → (ℕ → ZMod 2) := fun m n => doubleExpSeries.coeff (2 ^ (2 ^ (m + 1) + 1) * n + 0)
    let N : ℕ → ℕ := fun m => 2 ^ (2 ^ (m + 1) - 1)
    have hh_mem : ∀ m : ℕ, h m ∈ seriesQKernel (Fintype.card (ZMod 2)) doubleExpSeries := by
      intro m
      rw [ZMod.card]
      exact ⟨2 ^ (m + 1) + 1, 0, pow_pos (by omega) _, rfl⟩
    have hh_one : ∀ m : ℕ, h m (N m) = 1 := by
      intro m
      dsimp only [h, N, doubleExpSeries]
      have hexp : 2 ^ (2 ^ (m + 1) + 1) * 2 ^ (2 ^ (m + 1) - 1) + 0 = 2 ^ (2 ^ (m + 2)) := by
        rw [add_zero, ← pow_add]
        congr 1
        have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
        have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
        omega
      rw [hexp]
      have ht : isDoubleExpTwo (2 ^ (2 ^ (m + 2))) = true := (hde_spec _).mpr ⟨m + 2, rfl⟩
      simp only [ht, ↓reduceIte]
    have hh_zero : ∀ m n : ℕ, 0 ≤ n → n < N m → h m n = 0 := by
      intro m n _ hn
      dsimp only [h, doubleExpSeries]
      have hnot : isDoubleExpTwo (2 ^ (2 ^ (m + 1) + 1) * n + 0) = false := by
        cases hval : isDoubleExpTwo (2 ^ (2 ^ (m + 1) + 1) * n + 0)
        · rfl
        · exfalso
          obtain ⟨k, hk⟩ := (hde_spec _).mp hval
          rw [add_zero] at hk
          have hn_pos : 1 ≤ n := by
            by_contra h0
            have hn0 : n = 0 := by omega
            rw [hn0, mul_zero] at hk
            have : 0 < 2 ^ (2 ^ k) := pow_pos (by omega) _
            omega
          have hpow_gt : 2 ^ (2 ^ (m + 1)) < 2 ^ (2 ^ k) := by
            have h1 : 2 ^ (2 ^ (m + 1)) < 2 ^ (2 ^ (m + 1) + 1) :=
              Nat.pow_lt_pow_right (by omega) (by omega)
            have h2 : 2 ^ (2 ^ (m + 1) + 1) ≤ 2 ^ (2 ^ (m + 1) + 1) * n :=
              Nat.le_mul_of_pos_right _ hn_pos
            omega
          have h2k_gt : 2 ^ (m + 1) < 2 ^ k := by
            by_contra hle
            have h1 : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (m + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hk_ge : m + 2 ≤ k := by
            by_contra hlt
            have h1 : 2 ^ k ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h2k_ge : 2 ^ (m + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge
          have hpow_ge : 2 ^ (2 ^ (m + 2)) ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) h2k_ge
          have hprod_eq : 2 ^ (2 ^ (m + 2)) = 2 ^ (2 ^ (m + 1) + 1) * N m := by
            dsimp only [N]
            rw [← pow_add]
            congr 1
            have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
            have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
            omega
          rw [hprod_eq, ← hk] at hpow_ge
          have hpos : 0 < 2 ^ (2 ^ (m + 1) + 1) := pow_pos (by omega) _
          have hle_n : N m ≤ n := Nat.le_of_mul_le_mul_left hpow_ge hpos
          omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hN_strict : StrictMono N := by
      refine strictMono_nat_of_lt_succ fun m => ?_
      dsimp only [N]
      refine Nat.pow_lt_pow_right (by omega) ?_
      have h1 : 2 ^ (m + 1) < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
      omega
    exact not_isAlgebraicSeries_of_infinite_qKernel_witness (n0 := 0) h N hh_mem
      (fun _ => Nat.zero_le _) hN_strict hh_one hh_zero
  have hsq_not_alg : ¬ IsAlgebraicSeries squaresSeries := by
    let s : ℕ → (ℕ → ZMod 2) := fun t n => squaresSeries.coeff (2 ^ (2 * (t + 2)) * n + 1)
    let N : ℕ → ℕ := fun t => 2 ^ (2 * (t + 2) - 2) - 1
    let M : ℕ → ℕ := fun t => 2 ^ (2 * (t + 2) - 1) - 1
    have hs_mem : ∀ t : ℕ, s t ∈ seriesQKernel (Fintype.card (ZMod 2)) squaresSeries := by
      intro t
      rw [ZMod.card]
      refine ⟨2 * (t + 2), 1, ?_, rfl⟩
      have : 2 ^ 1 ≤ 2 ^ (2 * (t + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hMN_eq : ∀ t : ℕ, 2 ^ (2 * (t + 2)) * N t + 1 = (M t) ^ 2 := by
      intro t
      let a := 2 ^ (2 * (t + 2) - 2)
      have ha_pos : 1 ≤ a := Nat.one_le_pow _ 2 (by omega)
      have hN_eq : N t = a - 1 := rfl
      have hM_eq : M t = 2 * a - 1 := by
        dsimp only [M, a]
        congr 1
        have : 2 * (t + 2) - 1 = (2 * (t + 2) - 2) + 1 := by omega
        rw [this, pow_succ']
      have h4a : 2 ^ (2 * (t + 2)) = 4 * a := by
        dsimp only [a]
        have : 2 * (t + 2) = 2 + (2 * (t + 2) - 2) := by omega
        conv_lhs => rw [this]
        rw [pow_add]
        norm_num
      rw [hN_eq, hM_eq, h4a]
      zify [ha_pos, (show 1 ≤ 2 * a by omega)]
      ring
    have hs_one : ∀ t : ℕ, s t (N t) = 1 := by
      intro t
      dsimp only [s, squaresSeries]
      rw [hMN_eq t]
      have ht : isNatSquare ((M t) ^ 2) = true := (hsq_spec _).mpr ⟨M t, rfl⟩
      simp only [ht, ↓reduceIte]
    have hs_zero : ∀ t n : ℕ, 1 ≤ n → n < N t → s t n = 0 := by
      intro t n hn1 hnlt
      dsimp only [s, squaresSeries]
      have hnot : isNatSquare (2 ^ (2 * (t + 2)) * n + 1) = false := by
        cases hval : isNatSquare (2 ^ (2 * (t + 2)) * n + 1)
        · rfl
        · exfalso
          obtain ⟨m, hm⟩ := (hsq_spec _).mp hval
          have hm_ge2 : 2 ≤ m := by
            by_contra hlt
            have hle1 : m ≤ 1 := by omega
            have hsq1 : m ^ 2 ≤ 1 := by nlinarith
            have hpow : 1 ≤ 2 ^ (2 * (t + 2)) := Nat.one_le_pow _ 2 (by omega)
            nlinarith
          have hm_odd : m % 2 = 1 := by
            have heven : 2 ∣ 2 ^ (2 * (t + 2)) * n :=
              dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) n
            rcases heven with ⟨c, hc⟩
            have hsq_odd : m ^ 2 % 2 = 1 := by rw [← hm, hc]; omega
            by_contra hnotodd
            have hm0 : m % 2 = 0 := by omega
            have hsq0 : m ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hm0]
            omega
          have hdvd_prod : 2 ^ (2 * (t + 2)) ∣ (m - 1) * (m + 1) := by
            refine ⟨n, ?_⟩
            have h1 : (m - 1) * (m + 1) + 1 = m ^ 2 := by
              zify [(show 1 ≤ m by omega)]
              ring
            omega
          have hpow_step : 2 * (t + 2) = (2 * (t + 2) - 1) + 1 := by omega
          rw [hpow_step] at hdvd_prod
          have hcase := two_pow_dvd_consec_even (k := 2 * (t + 2) - 1) (by omega)
            (show 2 ∣ m - 1 by omega) (show 2 ∣ m + 1 by omega) (by omega) hdvd_prod
          have hm_ge_M : M t ≤ m := by
            rcases hcase with hd1 | hd2
            · have hle : 2 ^ (2 * (t + 2) - 1) ≤ m - 1 := Nat.le_of_dvd (by omega) hd1
              dsimp only [M]
              omega
            · have hle : 2 ^ (2 * (t + 2) - 1) ≤ m + 1 := Nat.le_of_dvd (by omega) hd2
              dsimp only [M]
              omega
          have hsq_ge : (M t) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm_ge_M 2
          rw [← hMN_eq t, ← hm] at hsq_ge
          have hpos : 0 < 2 ^ (2 * (t + 2)) := pow_pos (by omega) _
          nlinarith
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hN_pos : ∀ t : ℕ, 1 ≤ N t := by
      intro t
      dsimp only [N]
      have : 2 ^ 2 ≤ 2 ^ (2 * (t + 2) - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hN_strict : StrictMono N := by
      refine strictMono_nat_of_lt_succ fun t => ?_
      dsimp only [N]
      have hlt : 2 ^ (2 * (t + 2) - 2) < 2 ^ (2 * (t + 1 + 2) - 2) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hge : 1 ≤ 2 ^ (2 * (t + 2) - 2) := Nat.one_le_pow _ 2 (by omega)
      omega
    exact not_isAlgebraicSeries_of_infinite_qKernel_witness (n0 := 1) s N hs_mem hN_pos hN_strict
      hs_one hs_zero
  exact ⟨isPowTwo_spec, hde_spec, hsq_spec, hfred_eq, hfred_alg, hfred_not_rat,
    hfred3_not_alg, hfredQ_not_alg, hde_not_alg, hsq_not_alg⟩

end Cslib.RingTheory.ChristolAutomaticSeries
