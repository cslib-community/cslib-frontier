/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.QueryComplexity.Quantum.CollisionLowerBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Monoid

/-!
# Breaking the Minsky–Papert barrier for constant-depth circuits

This module formalizes Alexander Sherstov's breakthrough breaking the Minsky–Papert
`Ω(n ^ (1 / 3))` threshold-degree barrier for constant-depth circuits [Sherstov2018Breaking],
combining Sherstov's dual-pair hardness amplification from one-sided approximate degree with the
`Ω((n / log n) ^ (2 / 3))` one-sided approximate degree lower bound for element distinctness
(`elementDistinctness`) [AaronsonShi2004], [Kutin2005], [BunThaler2015].

## Overview

1. **One-sided approximate degree, strong LP duality, and Sherstov's dual pairs**:
   * A real polynomial `p ∈ lowDegree ℝ (Fin n) d` is a one-sided `ε`-approximator of `f`
     (`IsOneSidedApprox d ε f p`) if `1 ≤ p x` whenever `f x = true` and `|p x| ≤ ε` whenever
     `f x = false`.
   * Strong LP duality (`exists_isOneSidedDual_of_not_hasOneSidedApprox`) via compact-box
     Hahn–Banach separation yields a one-sided dual `ψ` orthogonal to degree `≤ d`, normalized to
     `∑ |ψ| = 1`, nonnegative on `f⁻¹(true)`, with `ε * ∑_{f = false} |ψ| ≤ ∑_{f = true} ψ`.
   * A Sherstov `(d₀, d₁)`-dual pair (`IsDualPair d₀ d₁ f ψ₀ ψ₁`) consists of `ψ₀ ⊥ deg < d₀` and
     `ψ₁ ⊥ deg < d₁` with `0 ≤ ψ₁ x`, `|ψ₀ x| ≤ ψ₁ x` on `f⁻¹(true)` and `ψ₀ x = max (ψ₁ x) 0` on
     `f⁻¹(false)`. Every `(d₀, d₁)`-dual pair with `1 ≤ min d₀ d₁` certifies
     `¬ IsPTF (min d₀ d₁ - 1) f` (`not_isPTF_of_isDualPair`), and every one-sided `1 / 3`-dual
     gives a `(1, d + 1)`-dual pair (`exists_isDualPair_of_isOneSidedDual`).
   * **Log-free hardness amplification (`exists_thresholdDual_norComp`,
     `not_isPTF_orComp_of_not_hasOneSidedApprox`)**: given `IsDualPair d₀ d₁ f ψ₀ ψ₁`, the explicit
     three-term tensor witness `(μ₁^⊗m - μ₀^⊗m) - ψ₀^⊗m` is a zero-error threshold dual for
     `norComp m f` of pure high degree `≥ min (m * d₀) d₁`. In particular, if
     `¬ HasOneSidedApprox d (1 / 3) f`, then `¬ IsPTF (min m (d + 1) - 1) (orComp m f)`.
2. **One-sided approximate degree of `elementDistinctness`**:
   * Because all injective inputs `Fin K ↪ Fin N` lie in a single `S_K × S_N`-orbit, orbit-averaging
     converts any one-sided `1 / 3`-approximator of `elementDistinctness K b` into a bounded
     `[0, 1]`-valued block-degree-`d` polynomial equal to `1` on injective inputs and `≤ 1 / 2` on
     non-injective inputs.
   * Birthday-paradox subset averaging over `K`-element subsets of `Fin N` (`K = 8 t`, `N = 8 t²`)
     produces a `[0, 1]`-valued degree-`d` indicator polynomial distinguishing `1`-to-`1` from
     `2`-to-`1` functions on `Fin N`, where `Cslib.Quantum.collision_isIndPoly_lower_bound`
     (`CollisionLowerBound.lean`) forces `N ≤ 9600 * d ^ 3`, yielding
     `¬ HasOneSidedApprox d (1 / 3) (elementDistinctness (8 * t) (Nat.clog 2 (8 * t ^ 2)))`
     whenever `1200 * d ^ 3 < t ^ 2` (`not_hasOneSidedApprox_elementDistinctness`).
3. **Depth-3 `AC⁰` threshold-degree lower bound beating Minsky–Papert**:
   * Setting `m = r ^ 2 + 1`, `K = 320 * r ^ 3`, `b = Nat.clog 2 (12800 * r ^ 6)` yields an
     explicit depth-3 `OR ∘ AND ∘ OR` function `bmpFunc r` on `Θ(r ^ 5 * log r)` bits with
     `¬ IsPTF (r ^ 2) (bmpFunc r)` (`not_isPTF_bmpFunc`), packaged as `bmpLang ∈ AC0Depth 3`
     (`bmpLang_mem_AC0Depth_three`, `bmpLang_mem_AC0GateDepth_four`, `bmpLang_mem_AC0`).
   * For every exponent `α < 2 / 5` (in particular `α = 1 / 3`, strictly breaking Minsky–Papert's
     `Ω(n ^ (1 / 3))` barrier [MinskyPapert1969]), no `O(n ^ α)`-degree PTF family computes
     `bmpLang` (`not_forall_isPTF_bmpLang_of_lt_two_fifths`, `not_forall_isPTF_bmpLang_one_third`).
4. **Pattern-matrix discrepancy, `PP^{cc}`, and randomized communication lifting**:
   * Every zero-error threshold dual `Φ` of pure high degree `> d` yields an explicit distribution
     `ν` under which `discrepancy ν (patternFun n k F) ≤ 1 / √(k ^ (d + 1))`
     (`exists_discrepancy_patternFun_le_of_thresholdDual`).
   * Lifting `bmpFunc r` gives discrepancy `≤ 2 ^ (-(r ^ 2 + 1))` =
     `2 ^ (-Ω((N / log N) ^ (2 / 5)))`, exponential `PP^{cc}` lower bounds, and
     `Ω((N / log N) ^ (2 / 5))` bounded-error public- and private-coin randomized communication
     lower bounds (`exists_discrepancy_le_bmpPattern`, `two_mul_pow_le_of_solves_bmpPattern`,
     `publicCoin_ecomplexity_bmpPattern_ge`, `privateCoin_ecomplexity_bmpPattern_ge`).

## Main definitions

* `Cslib.BitString.IsOneSidedApprox`, `Cslib.BitString.HasOneSidedApprox`: one-sided
  `ε`-approximating low-degree real polynomials for a Boolean function.
* `Cslib.BitString.IsOneSidedDual`, `Cslib.BitString.IsThresholdDual`,
  `Cslib.BitString.IsDualPair`: dual witnesses for one-sided approximate degree, exact threshold
  degree, and Sherstov `(d₀, d₁)`-dual pairs.
* `Cslib.BitString.orComp`, `Cslib.BitString.norComp`: block `OR` and `NOR` compositions.
* `Cslib.BitString.bmpBlocks`, `Cslib.BitString.bmpBitWidth`, `Cslib.BitString.bmpOuterFanIn`,
  `Cslib.BitString.bmpInputLen`, `Cslib.BitString.bmpFunc`, `Cslib.BitString.bmpSlice`,
  `Cslib.BitString.bmpLang`: explicit polynomial-size depth-3 `OR ∘ ED` variant (not read-once;
  achieving `Ω((n / log n) ^ (2 / 5))`, see `## Scope`) and its language.

## Main results

* `Cslib.BitString.exists_isOneSidedDual_of_not_hasOneSidedApprox`: strong LP duality for
  one-sided approximate degree.
* `Cslib.BitString.exists_isDualPair_of_isOneSidedDual`,
  `Cslib.BitString.exists_thresholdDual_norComp`,
  `Cslib.BitString.not_isPTF_orComp_of_not_hasOneSidedApprox`: Sherstov's log-free hardness
  amplification from one-sided approximate degree to exact threshold degree.
* `Cslib.BitString.le_mul_cube_of_hasOneSidedApprox_elementDistinctness`,
  `Cslib.BitString.not_hasOneSidedApprox_elementDistinctness`,
  `Cslib.BitString.not_hasOneSidedApprox_elementDistinctness_cube`: `Ω((n / log n) ^ (2 / 3))`
  one-sided approximate degree lower bound for `Cslib.Circuits.Boolean.elementDistinctness`.
* `Cslib.BitString.exists_depth_three_circuit_bmpFunc`,
  `Cslib.BitString.bmpLang_mem_AC0Depth_three`, `Cslib.BitString.bmpLang_mem_AC0GateDepth_four`,
  `Cslib.BitString.bmpLang_mem_AC0`: depth-3 `OR ∘ AND ∘ OR` polynomial-size `AC⁰` membership.
* `Cslib.BitString.not_isPTF_bmpFunc`, `Cslib.BitString.not_forall_isPTF_bmpLang_of_lt_two_fifths`,
  `Cslib.BitString.not_forall_isPTF_bmpLang_one_third`: `Ω((n / log n) ^ (2 / 5))` threshold-degree
  lower bound shattering Minsky–Papert's `Ω(n ^ (1 / 3))` barrier.
* `Cslib.BitString.exists_discrepancy_patternFun_le_of_thresholdDual`,
  `Cslib.BitString.exists_discrepancy_le_bmpPattern`,
  `Cslib.BitString.two_mul_pow_le_of_solves_bmpPattern`,
  `Cslib.BitString.publicCoin_ecomplexity_bmpPattern_ge`,
  `Cslib.BitString.privateCoin_ecomplexity_bmpPattern_ge`: pattern-matrix discrepancy
  `2 ^ (-Ω((N / log N) ^ (2 / 5)))`, `PP^{cc}`, and randomized communication lower bounds.

## Scope

This module formalizes Sherstov's log-free one-sided-to-threshold hardness amplification, the
`Ω((n / log n) ^ (2 / 3))` one-sided approximate degree lower bound for canonical
`elementDistinctness`, the resulting depth-3 `AC⁰` `Ω((n / log n) ^ (2 / 5))` threshold-degree
lower bound breaking the Minsky–Papert `Ω(n ^ (1 / 3))` barrier, and its pattern-matrix
discrepancy (`2 ^ (-Ω((N / log N) ^ (2 / 5)))`), `PP^{cc}`, and bounded-error randomized
communication consequences. Sherstov's iterative depth-`k` read-once `NOR` tree hierarchy
(`Ω(n ^ ((k - 1) / (2 k - 1)))` approaching `n ^ (1 / 2)`) and subsequent smooth-dual sign-rank /
`UPP^{cc}` extensions beyond `2 ^ Ω(n ^ (1 / 3))` are outside this module's scope. The primary
journal text of [Sherstov2018Breaking] was not directly consulted for theorem-level locators;
statements below follow this library's exact models.

## References

* [A. A. Sherstov, *Breaking the Minsky–Papert Barrier for Constant-Depth
  Circuits*][Sherstov2018Breaking]
* [M. Minsky, S. Papert, *Perceptrons*][MinskyPapert1969]
* [S. Aaronson, Y. Shi, *Quantum Lower Bounds for the Collision and the Element Distinctness
  Problems*][AaronsonShi2004]
* [S. Kutin, *Quantum Lower Bound for the Collision Problem with Small Range*][Kutin2005]
* [M. Bun, J. Thaler, *Dual Lower Bounds for Approximate Degree and Markov–Bernstein
  Inequalities*][BunThaler2015]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Finset
open scoped BigOperators Pointwise

/-! ### Part 1: One-sided approximate degree, strong LP duality, and Sherstov dual pairs -/

/-- A real polynomial `p` of degree at most `d` is a *one-sided `ε`-approximator* of
`f : BooleanFunction n` when `1 ≤ p x` on `f⁻¹(true)` and `|p x| ≤ ε` on `f⁻¹(false)`
[Sherstov2018Breaking], [BunThaler2015]. -/
@[expose] def IsOneSidedApprox {n : ℕ} (d : ℕ) (ε : ℝ) (f : BooleanFunction n)
    (p : BitString n → ℝ) : Prop :=
  p ∈ lowDegree ℝ (Fin n) d ∧
    (∀ x, f x = true → 1 ≤ p x) ∧
    (∀ x, f x = false → |p x| ≤ ε)

/-- `f : BooleanFunction n` admits a one-sided `ε`-approximating polynomial of degree at most
`d`. -/
@[expose] def HasOneSidedApprox {n : ℕ} (d : ℕ) (ε : ℝ) (f : BooleanFunction n) : Prop :=
  ∃ p : BitString n → ℝ, IsOneSidedApprox d ε f p

/-- A *one-sided `ε`-dual witness* for `f : BooleanFunction n` at degree `d`: `ψ` is orthogonal to
all characters of size `≤ d`, has `ℓ¹`-norm `1`, is nonnegative on `f⁻¹(true)`, and satisfies
`ε * ∑_{f = false} |ψ| ≤ ∑_{f = true} ψ` [Sherstov2018Breaking]. -/
@[expose] def IsOneSidedDual {n : ℕ} (d : ℕ) (ε : ℝ) (f : BooleanFunction n)
    (ψ : BitString n → ℝ) : Prop :=
  (∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0) ∧
    (∑ x : BitString n, |ψ x| = 1) ∧
    (∀ x : BitString n, f x = true → 0 ≤ ψ x) ∧
    (ε * ∑ x : BitString n, (if f x = false then |ψ x| else 0) ≤
      ∑ x : BitString n, (if f x = true then ψ x else 0))

/-- A *zero-error threshold dual* for `f : BooleanFunction n` at degree `d`: `Φ` is orthogonal to
all characters of size `≤ d`, has `ℓ¹`-norm `1`, and agrees in sign with `signVal (f x)` at every
point `x` (so `∑ x, Φ x * signVal (f x) = 1`). -/
@[expose] def IsThresholdDual {n : ℕ} (d : ℕ) (f : BooleanFunction n)
    (Φ : BitString n → ℝ) : Prop :=
  (∀ S : Finset (Fin n), #S ≤ d → fourierCoeff Φ S = 0) ∧
    (∑ x : BitString n, |Φ x| = 1) ∧
    (∀ x : BitString n, 0 ≤ signVal (f x) * Φ x)

/-- Dividing a real-valued function on `BitString n` by `Z` divides its Fourier coefficients by
`Z`. -/
private theorem fourierCoeff_div {n : ℕ} (g : BitString n → ℝ) (Z : ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => g x / Z) S = fourierCoeff g S / Z := by
  simp only [fourierCoeff, Fintype.expect_eq_sum_div_card]
  have hsum : ∑ x : BitString n, g x / Z * chi ℝ S x =
      (∑ x : BitString n, g x * chi ℝ S x) / Z := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => by ring
  rw [hsum, div_div, mul_comm Z, ← div_div]

/-- Normalize an unnormalized non-zero signed dual into an `IsThresholdDual`. -/
private theorem exists_isThresholdDual_of_unnormalized {n d : ℕ} {f : BooleanFunction n}
    {Ψ : BitString n → ℝ}
    (horth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff Ψ S = 0)
    (hsign : ∀ x : BitString n, 0 ≤ signVal (f x) * Ψ x)
    (hpos : 0 < ∑ x : BitString n, |Ψ x|) :
    ∃ Φ : BitString n → ℝ, IsThresholdDual d f Φ := by
  set Z := ∑ x : BitString n, |Ψ x|
  refine ⟨fun x => Ψ x / Z, fun S hS => by rw [fourierCoeff_div, horth S hS, zero_div], ?_,
    fun x => by rw [mul_div_assoc']; exact div_nonneg (hsign x) hpos.le⟩
  have hsum : ∑ x : BitString n, |Ψ x / Z| = (∑ x, |Ψ x|) / Z := by
    rw [sum_div]
    exact sum_congr rfl fun x _ => by rw [abs_div, abs_of_pos hpos]
  rw [hsum, div_self hpos.ne']

/-- Any zero-error threshold dual at degree `d` rules out every degree-`d` polynomial threshold
function computing `f`. -/
theorem not_isPTF_of_isThresholdDual {n d : ℕ} {f : BooleanFunction n} {Φ : BitString n → ℝ}
    (hΦ : IsThresholdDual d f Φ) : ¬ IsPTF d f := by
  intro hptf
  obtain ⟨p, hpT, hpos⟩ := hptf
  have horth_sum : ∑ x : BitString n, Φ x * p x = 0 := by
    have h1 := expect_mul_eq_sum_of_fourierCoeff_eq_zero hpT Φ
    have hzero : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => #S ≤ d),
        fourierCoeff Φ S * fourierCoeff p S = 0 :=
      sum_eq_zero fun S hS => by rw [hΦ.1 S (mem_filter.1 hS).2, zero_mul]
    rw [hzero, Fintype.expect_eq_sum_div_card] at h1
    have hcard : (Fintype.card (BitString n) : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.1 h1).resolve_right hcard
  have hmul (x : BitString n) : Φ x * p x = (signVal (f x) * Φ x) * (signVal (f x) * p x) := by
    have hs : signVal (f x) * signVal (f x) = 1 := signVal_mul_self (f x)
    calc Φ x * p x = 1 * (Φ x * p x) := (one_mul _).symm
      _ = (signVal (f x) * signVal (f x)) * (Φ x * p x) := by rw [hs]
      _ = (signVal (f x) * Φ x) * (signVal (f x) * p x) := by ring
  have hnonneg : ∀ x : BitString n, 0 ≤ Φ x * p x := fun x => by
    rw [hmul x]
    exact mul_nonneg (hΦ.2.2 x) (hpos x).le
  have hex : ∃ x : BitString n, Φ x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x : BitString n, |Φ x| = 0 := sum_eq_zero fun x _ => by rw [hall x, abs_zero]
    linarith [hΦ.2.1]
  obtain ⟨x₀, hx₀⟩ := hex
  have hstrict : 0 < Φ x₀ * p x₀ := by
    have h1 : 0 < signVal (f x₀) * Φ x₀ := lt_of_le_of_ne (hΦ.2.2 x₀) (by
      intro heq
      rcases mul_eq_zero.1 heq.symm with hs | hφ
      · cases hfx : f x₀ <;> simp [hfx, signVal] at hs
      · exact hx₀ hφ)
    rw [hmul x₀]
    exact mul_pos h1 (hpos x₀)
  have hsum_pos : 0 < ∑ x : BitString n, Φ x * p x :=
    sum_pos' (fun x _ => hnonneg x) ⟨x₀, mem_univ x₀, hstrict⟩
  linarith

/-- Any zero-error threshold dual at degree `d` is also a `PatternMatrix.IsDualPoly d 1 f Φ`. -/
theorem isDualPoly_one_of_isThresholdDual {n d : ℕ} {f : BooleanFunction n}
    {Φ : BitString n → ℝ} (hΦ : IsThresholdDual d f Φ) : IsDualPoly d 1 f Φ := by
  refine ⟨hΦ.1, hΦ.2.1, ?_⟩
  have hterm (x : BitString n) : Φ x * signVal (f x) = |Φ x| := by
    have h1 : 0 ≤ signVal (f x) * Φ x := hΦ.2.2 x
    rw [mul_comm, ← abs_of_nonneg h1, abs_mul, abs_signVal, one_mul]
  rw [sum_congr rfl fun x _ => hterm x, hΦ.2.1]

/-- The Minkowski sum of `lowDegree ℝ (Fin n) d` and any compact set `B` is closed. -/
private theorem isClosed_lowDegree_add_compact {n d : ℕ} {B : Set (BitString n → ℝ)}
    (hB : IsCompact B) : IsClosed ((lowDegree ℝ (Fin n) d : Set (BitString n → ℝ)) + B) :=
  IsSeqClosed.isClosed fun _ x hseq hlim => by
    choose p hp e he hpe using hseq
    obtain ⟨e₀, he₀, φ, hφ_mono, hφ_lim⟩ := hB.tendsto_subseq he
    have hp_lim : Filter.Tendsto (fun m => p (φ m)) Filter.atTop (nhds (x - e₀)) :=
      ((hlim.comp hφ_mono.tendsto_atTop).sub hφ_lim).congr fun m =>
        (eq_sub_of_add_eq (hpe (φ m))).symm
    exact ⟨x - e₀, (Submodule.isClosed_of_finiteDimensional (lowDegree ℝ (Fin n) d)).mem_of_tendsto
      hp_lim (Filter.Eventually.of_forall fun m => hp (φ m)), e₀, he₀, sub_add_cancel x e₀⟩

/-- Dividing a penalized one-sided dual `w` by its positive `ℓ¹` norm `Z = ∑ |w|` preserves
orthogonality, produces unit `ℓ¹` norm, and preserves the strict penalized inequality. -/
private theorem normalize_penalizedOneSidedDual {n d : ℕ} {ε : ℝ} {f : BooleanFunction n} {M : ℕ}
    {w : BitString n → ℝ}
    (horth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff w S = 0)
    (hnorm_pos : 0 < ∑ z : BitString n, |w z|)
    (hineq : (M : ℝ) * ∑ z : BitString n, (if f z = true ∧ w z < 0 then -w z else 0) +
      ε * ∑ z : BitString n, (if f z = false then |w z| else 0) <
      ∑ z : BitString n, (if f z = true then w z else 0)) :
    let w' : BitString n → ℝ := fun z => w z / ∑ x, |w x|
    (∀ S : Finset (Fin n), #S ≤ d → fourierCoeff w' S = 0) ∧
    (∑ z : BitString n, |w' z| = 1) ∧
    ((M : ℝ) * ∑ z : BitString n, (if f z = true ∧ w' z < 0 then -w' z else 0) +
      ε * ∑ z : BitString n, (if f z = false then |w' z| else 0) <
      ∑ z : BitString n, (if f z = true then w' z else 0)) := by
  set Z := ∑ x : BitString n, |w x|
  refine ⟨fun S hS => by rw [fourierCoeff_div, horth S hS, zero_div], ?_, ?_⟩
  · have hsum : ∑ z : BitString n, |w z / Z| = (∑ z, |w z|) / Z := by
      rw [sum_div]
      exact sum_congr rfl fun z _ => by rw [abs_div, abs_of_pos hnorm_pos]
    rw [hsum, div_self hnorm_pos.ne']
  · have hiff (z : BitString n) : w z / Z < 0 ↔ w z < 0 :=
      ⟨fun h => (div_neg_iff.1 h).elim (fun ⟨_, hZ⟩ => absurd hZ hnorm_pos.not_gt) And.left,
       fun h => div_neg_of_neg_of_pos h hnorm_pos⟩
    have hL : (M : ℝ) * ∑ z : BitString n, (if f z = true ∧ w z / Z < 0 then -(w z / Z) else 0) +
        ε * ∑ z : BitString n, (if f z = false then |w z / Z| else 0) =
        ((M : ℝ) * ∑ z : BitString n, (if f z = true ∧ w z < 0 then -w z else 0) +
          ε * ∑ z : BitString n, (if f z = false then |w z| else 0)) / Z := by
      rw [add_div, mul_div_assoc, mul_div_assoc, sum_div, sum_div]
      congr 1
      · congr 1
        exact sum_congr rfl fun z _ => by simp only [hiff]; split_ifs <;> ring
      · congr 1
        exact sum_congr rfl fun z _ => by
          split_ifs
          · rw [abs_div, abs_of_pos hnorm_pos]
          · simp
    have hR : ∑ z : BitString n, (if f z = true then w z / Z else 0) =
        (∑ z : BitString n, (if f z = true then w z else 0)) / Z := by
      rw [sum_div]
      exact sum_congr rfl fun z _ => by split_ifs <;> simp
    rw [hL, hR]
    exact div_lt_div_of_pos_right hineq hnorm_pos

/-- Finite-penalty Hahn–Banach separation for one-sided approximate degree: for every penalty
`M : ℕ`, if `0 < ε` and `¬ HasOneSidedApprox d ε f`, then there exists a unit-`ℓ¹` dual `w`
orthogonal to `lowDegree ℝ (Fin n) d` satisfying
`M * ∑_{f = true, w < 0} (-w) + ε * ∑_{f = false} |w| < ∑_{f = true} w`. -/
private theorem exists_penalizedOneSidedDual_of_not_hasOneSidedApprox {n d : ℕ} {ε : ℝ}
    {f : BooleanFunction n} (hε : 0 < ε) (hnot : ¬ HasOneSidedApprox d ε f) (M : ℕ) :
    ∃ w : BitString n → ℝ,
      (∀ S : Finset (Fin n), #S ≤ d → fourierCoeff w S = 0) ∧
      (∑ z : BitString n, |w z| = 1) ∧
      ((M : ℝ) * ∑ z : BitString n, (if f z = true ∧ w z < 0 then -w z else 0) +
        ε * ∑ z : BitString n, (if f z = false then |w z| else 0) <
        ∑ z : BitString n, (if f z = true then w z else 0)) := by
  classical
  let E := BitString n → ℝ
  let V : Set E := (lowDegree ℝ (Fin n) d : Set E)
  let F_ind : E := fun z => if f z then 1 else 0
  let B : Set E := Set.pi Set.univ fun z : BitString n =>
    if f z then Set.Icc (-(M : ℝ)) 0 else Set.Icc (-ε) ε
  let K : Set E := V + B
  have hB_compact : IsCompact B := isCompact_univ_pi fun z => by
    by_cases hz : f z = true <;> simp [hz, isCompact_Icc]
  have hK_conv : Convex ℝ K := (lowDegree ℝ (Fin n) d).convex.add (convex_pi fun z _ => by
    by_cases hz : f z = true <;> simp [hz, convex_Icc])
  have hK_closed : IsClosed K := isClosed_lowDegree_add_compact hB_compact
  have hF_notMem : F_ind ∉ K := by
    rintro ⟨p, hpV, e, heB, hpe⟩
    refine hnot ⟨p, hpV, fun z hz => ?_, fun z hz => ?_⟩
    · have hze := heB z (Set.mem_univ z)
      have hsum : p z + e z = 1 := by
        simpa only [F_ind, hz, ↓reduceIte] using (Pi.add_apply p e z).symm.trans (congrFun hpe z)
      simp only [hz, ↓reduceIte, Set.mem_Icc] at hze
      linarith
    · have hze := heB z (Set.mem_univ z)
      have hsum : p z + e z = 0 := by
        simpa only [F_ind, hz, Bool.false_eq_true, ↓reduceIte] using
          (Pi.add_apply p e z).symm.trans (congrFun hpe z)
      simp only [hz, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] at hze
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hF_notMem
  let w : E := fun z => L (Pi.single z 1)
  have hL_eq (g : E) : L g = ∑ z : BitString n, w z * g z := by
    have hg : g = ∑ z : BitString n, g z • Pi.single z (1 : ℝ) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    rw [map_sum]
    exact sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h0B : (0 : E) ∈ B := fun z _ => by
    change (0 : ℝ) ∈ if f z = true then Set.Icc (-(M : ℝ)) 0 else Set.Icc (-ε) ε
    cases f z <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) M], by linarith⟩
  have hu_pos : 0 < u := by
    simpa using hL_lt 0 ⟨0, Submodule.zero_mem _, 0, h0B, add_zero 0⟩
  have hL_vanish (p : E) (hp : p ∈ lowDegree ℝ (Fin n) d) : L p = 0 := by
    by_contra hne
    have hlt := hL_lt (((|u| + 1) / L p) • p)
      ⟨((|u| + 1) / L p) • p, Submodule.smul_mem _ _ hp, 0, h0B, add_zero _⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith [le_abs_self u]
  let eM : E := fun z =>
    if f z then (if w z < 0 then -(M : ℝ) else 0) else (if 0 ≤ w z then ε else -ε)
  have heMB : eM ∈ B := fun z _ => by
    dsimp only [eM]
    cases f z <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
      split_ifs <;> exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) M], by linarith⟩
  have hLeM : L eM =
      (M : ℝ) * ∑ z : BitString n, (if f z = true ∧ w z < 0 then -w z else 0) +
      ε * ∑ z : BitString n, (if f z = false then |w z| else 0) := by
    rw [hL_eq eM, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    dsimp only [eM]
    cases f z
    · simp only [Bool.false_eq_true, ↓reduceIte, false_and, mul_zero, zero_add]
      split_ifs with hw
      · rw [abs_of_nonneg hw]; ring
      · rw [abs_of_neg (not_le.1 hw)]; ring
    · simp only [↓reduceIte, Bool.true_eq_false, mul_zero, add_zero, true_and]
      split_ifs <;> ring
  have hLF : L F_ind = ∑ z : BitString n, (if f z = true then w z else 0) := by
    rw [hL_eq F_ind]
    exact sum_congr rfl fun z _ => by dsimp only [F_ind]; split_ifs <;> ring
  have hineq :
      (M : ℝ) * ∑ z : BitString n, (if f z = true ∧ w z < 0 then -w z else 0) +
      ε * ∑ z : BitString n, (if f z = false then |w z| else 0) <
      ∑ z : BitString n, (if f z = true then w z else 0) := by
    rw [← hLeM, ← hLF]
    exact (hL_lt eM ⟨0, Submodule.zero_mem _, eM, heMB, zero_add eM⟩).trans hu_lt
  have hnorm_pos : 0 < ∑ z : BitString n, |w z| := by
    by_contra hle
    have h0 : ∀ z, w z = 0 := fun z => abs_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1
        (le_antisymm (not_lt.1 hle) (sum_nonneg fun _ _ => abs_nonneg _)) z (mem_univ z))
    have hLF0 : L F_ind = 0 := by rw [hLF]; exact sum_eq_zero fun z _ => by simp [h0 z]
    linarith
  exact ⟨fun z => w z / ∑ x, |w x|, normalize_penalizedOneSidedDual
    (fun S hS => by
      have hLchi := hL_vanish (chi ℝ S) (lowDegree_mono hS (chi_mem_lowDegree S))
      rw [fourierCoeff, Fintype.expect_eq_sum_div_card, ← hL_eq, hLchi, zero_div])
    hnorm_pos hineq⟩

/-- **Strong LP duality for one-sided approximate degree** [Sherstov2018Breaking]: if `0 < ε` and
`f : BooleanFunction n` admits no one-sided `ε`-approximating polynomial of degree at most `d`,
then `f` admits a one-sided `ε`-dual witness `ψ` (`IsOneSidedDual d ε f ψ`). -/
theorem exists_isOneSidedDual_of_not_hasOneSidedApprox {n d : ℕ} {ε : ℝ} {f : BooleanFunction n}
    (hε : 0 < ε) (hnot : ¬ HasOneSidedApprox d ε f) :
    ∃ ψ : BitString n → ℝ, IsOneSidedDual d ε f ψ := by
  classical
  choose w hw_orth hw_l1 hw_ineq using
    exists_penalizedOneSidedDual_of_not_hasOneSidedApprox hε hnot
  have hcube_compact : IsCompact (Set.pi Set.univ fun _ : BitString n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hw_mem : ∀ M : ℕ, w M ∈ Set.pi Set.univ fun _ : BitString n => Set.Icc (-1 : ℝ) 1 :=
    fun M z _ => abs_le.1 <| by
      simpa only [hw_l1 M] using
        single_le_sum (f := fun y : BitString n => |w M y|) (fun _ _ => abs_nonneg _) (mem_univ z)
  obtain ⟨ψ, -, φ, hφ_mono, hφ_lim⟩ := hcube_compact.tendsto_subseq hw_mem
  have hcoord (z : BitString n) :
      Filter.Tendsto (fun k => w (φ k) z) Filter.atTop (nhds (ψ z)) :=
    (continuous_apply z).continuousAt.tendsto.comp hφ_lim
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro S hS
    have hlim : Filter.Tendsto (fun k => fourierCoeff (w (φ k)) S) Filter.atTop
        (nhds (fourierCoeff ψ S)) := by
      simp only [fourierCoeff, Fintype.expect_eq_sum_div_card]
      exact (tendsto_finsetSum _ fun z _ => (hcoord z).mul_const _).div_const _
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr fun k => (hw_orth (φ k) S hS).symm)
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun z _ => (hcoord z).abs)
      (tendsto_const_nhds.congr fun k => (hw_l1 (φ k)).symm)
  · intro z hz
    by_contra hlt
    push Not at hlt
    have hneg_pos : 0 < -ψ z := by linarith
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 (hcoord z) ((-ψ z) / 2) (by linarith)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 / (-ψ z))
    set k := max K₁ k₀
    have hk_gt : 2 / (-ψ z) < (φ k : ℝ) :=
      hk₀.trans_le (by exact_mod_cast (le_max_right K₁ k₀).trans (hφ_mono.id_le k))
    have hdist := hK₁ k (le_max_left K₁ k₀)
    rw [Real.dist_eq, abs_lt] at hdist
    have hw_lt0 : w (φ k) z < 0 := by linarith
    have hsingle : -w (φ k) z ≤
        ∑ y : BitString n, (if f y = true ∧ w (φ k) y < 0 then -w (φ k) y else 0) := by
      simpa only [hz, hw_lt0, and_self, ↓reduceIte] using single_le_sum
        (f := fun y : BitString n => if f y = true ∧ w (φ k) y < 0 then -w (φ k) y else 0)
        (fun y _ => by split_ifs with hy; exacts [by linarith [hy.2], le_rfl]) (mem_univ z)
    have hterm2_nn : 0 ≤ ε * ∑ y : BitString n, (if f y = false then |w (φ k) y| else 0) :=
      mul_nonneg hε.le (sum_nonneg fun y _ => by split_ifs <;> positivity)
    have hrhs_le : ∑ y : BitString n, (if f y = true then w (φ k) y else 0) ≤ 1 := by
      calc ∑ y : BitString n, (if f y = true then w (φ k) y else 0)
          ≤ ∑ y : BitString n, |w (φ k) y| :=
            sum_le_sum fun y _ => by split_ifs; exacts [le_abs_self _, abs_nonneg _]
        _ = 1 := hw_l1 (φ k)
    have hprod_le : (φ k : ℝ) * (-w (φ k) z) < 1 :=
      (mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)).trans_lt
        ((by linarith [hw_ineq (φ k)] : _ < _).trans_le hrhs_le)
    have h1 : 2 < (φ k : ℝ) * (-ψ z) := (div_lt_iff₀ hneg_pos).1 hk_gt
    have h3 := mul_lt_mul_of_pos_left (by linarith : (-ψ z) / 2 < -w (φ k) z)
      (lt_trans (by positivity) hk_gt)
    linarith
  · have hlimL : Filter.Tendsto
        (fun k => ε * ∑ z : BitString n, (if f z = false then |w (φ k) z| else 0))
        Filter.atTop
        (nhds (ε * ∑ z : BitString n, (if f z = false then |ψ z| else 0))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun z _ => by
        by_cases hz : f z = false
        · simp only [hz, ↓reduceIte]; exact (hcoord z).abs
        · simp only [hz]; exact tendsto_const_nhds)
    have hlimR : Filter.Tendsto
        (fun k => ∑ z : BitString n, (if f z = true then w (φ k) z else 0))
        Filter.atTop
        (nhds (∑ z : BitString n, (if f z = true then ψ z else 0))) :=
      tendsto_finsetSum _ fun z _ => by
        by_cases hz : f z = true
        · simp only [hz, ↓reduceIte]; exact hcoord z
        · simp only [hz]; exact tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall fun k => ?_)
    have hfirst_nn :
        0 ≤ (φ k : ℝ) * ∑ z : BitString n, (if f z = true ∧ w (φ k) z < 0 then -w (φ k) z else 0) :=
      mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun z _ => by split_ifs with hz; exacts [by linarith [hz.2], le_rfl])
    linarith [hw_ineq (φ k)]

/-- A Sherstov `(d₀, d₁)`-dual pair `(ψ₀, ψ₁)` for `f : BooleanFunction n`
[Sherstov2018Breaking]: `ψ₀` is orthogonal to degree `< d₀`, `ψ₁` is orthogonal to degree `< d₁`,
on `f⁻¹(true)` we have `0 ≤ ψ₁ x` and `|ψ₀ x| ≤ ψ₁ x`, on `f⁻¹(false)` we have
`ψ₀ x = max (ψ₁ x) 0`, and `0 < ∑_{f = true} ψ₁`. -/
@[expose] def IsDualPair {n : ℕ} (d₀ d₁ : ℕ) (f : BooleanFunction n)
    (ψ₀ ψ₁ : BitString n → ℝ) : Prop :=
  (∀ S : Finset (Fin n), #S < d₀ → fourierCoeff ψ₀ S = 0) ∧
    (∀ S : Finset (Fin n), #S < d₁ → fourierCoeff ψ₁ S = 0) ∧
    (∀ x : BitString n, f x = true → 0 ≤ ψ₁ x ∧ |ψ₀ x| ≤ ψ₁ x) ∧
    (∀ x : BitString n, f x = false → ψ₀ x = max (ψ₁ x) 0) ∧
    (0 < ∑ x : BitString n, (if f x = true then ψ₁ x else 0))

/-- **Dual pair implies threshold-degree lower bound** [Sherstov2018Breaking]: if `f` admits a
`(d₀, d₁)`-dual pair with `1 ≤ min d₀ d₁`, then `¬ IsPTF (min d₀ d₁ - 1) f`, witnessed by
`ψ₀ - ψ₁` (matching `signVal true = -1` and `signVal false = 1`). -/
theorem not_isPTF_of_isDualPair {n d₀ d₁ : ℕ} {f : BooleanFunction n} {ψ₀ ψ₁ : BitString n → ℝ}
    (hdp : IsDualPair d₀ d₁ f ψ₀ ψ₁) (hd : 1 ≤ min d₀ d₁) :
    ¬ IsPTF (min d₀ d₁ - 1) f := by
  obtain ⟨h0_orth, h1_orth, htrue, hfalse, hpos⟩ := hdp
  set Φ : BitString n → ℝ := fun x => ψ₀ x - ψ₁ x
  have hΦ_orth : ∀ S : Finset (Fin n), #S ≤ min d₀ d₁ - 1 → fourierCoeff Φ S = 0 := by
    intro S hS
    have hlt0 : #S < d₀ := by omega
    have hlt1 : #S < d₁ := by omega
    have hsub : fourierCoeff Φ S = fourierCoeff ψ₀ S - fourierCoeff ψ₁ S := by
      simp only [fourierCoeff, Φ, Fintype.expect_eq_sum_div_card, sub_mul, sum_sub_distrib, sub_div]
    rw [hsub, h0_orth S hlt0, h1_orth S hlt1, sub_self]
  have hΦ_sign : ∀ x : BitString n, 0 ≤ signVal (f x) * Φ x := by
    intro x
    cases hfx : f x
    · rw [signVal_false]
      have h0 := hfalse x hfx
      have hle : ψ₁ x ≤ max (ψ₁ x) 0 := le_max_left _ _
      dsimp only [Φ]
      linarith
    · rw [signVal_true]
      have h1 := (htrue x hfx).2
      have hle : ψ₀ x ≤ ψ₁ x := (abs_le.1 h1).2
      dsimp only [Φ]
      linarith
  have hΦ_l1_pos : 0 < ∑ x : BitString n, |Φ x| := by
    have hd1 : 0 < d₁ := by omega
    have hsum1 : ∑ x : BitString n, ψ₁ x = 0 := by
      have h := h1_orth ∅ (by simpa using hd1)
      rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at h
      exact (div_eq_zero_iff.1 h).resolve_right (by positivity)
    have hsplit : ∑ x : BitString n, ψ₁ x =
        (∑ x : BitString n, if f x = true then ψ₁ x else 0) +
        (∑ x : BitString n, if f x = false then ψ₁ x else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => by cases f x <;> simp
    have hfalse_neg : ∑ x : BitString n, (if f x = false then ψ₁ x else 0) < 0 := by linarith
    have hle_abs : -(∑ x : BitString n, if f x = false then ψ₁ x else 0) ≤
        ∑ x : BitString n, |Φ x| := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun x _ => ?_
      cases hfx : f x
      · simp only [↓reduceIte]
        have h0 := hfalse x hfx
        have hmax0 : 0 ≤ max (ψ₁ x) 0 := le_max_right _ _
        have hΦx : -ψ₁ x ≤ ψ₀ x - ψ₁ x := by linarith
        exact hΦx.trans (le_abs_self (Φ x))
      · simp only [Bool.true_eq_false, ↓reduceIte, neg_zero]
        exact abs_nonneg _
    linarith
  obtain ⟨Φ', hΦ'⟩ := exists_isThresholdDual_of_unnormalized hΦ_orth hΦ_sign hΦ_l1_pos
  exact not_isPTF_of_isThresholdDual hΦ'

/-- **Sherstov's base dual-pair lemma** [Sherstov2018Breaking]: every one-sided `ε`-dual witness
`ψ₁` (`IsOneSidedDual d ε f ψ₁`) with `1 / 3 ≤ ε` yields a `(1, d + 1)`-dual pair `(ψ₀, ψ₁)` for
`f`. -/
theorem exists_isDualPair_of_isOneSidedDual {n d : ℕ} {ε : ℝ} {f : BooleanFunction n}
    {ψ₁ : BitString n → ℝ} (hε : 1 / 3 ≤ ε) (hψ : IsOneSidedDual d ε f ψ₁) :
    ∃ ψ₀ : BitString n → ℝ, IsDualPair 1 (d + 1) f ψ₀ ψ₁ := by
  obtain ⟨horth, hl1, htrue, hcorr⟩ := hψ
  set s : ℝ := ∑ x : BitString n, (if f x = true then ψ₁ x else 0)
  set η : ℝ := ∑ x : BitString n, (if f x = false then max (ψ₁ x) 0 else 0)
  have hsum_all : ∑ x : BitString n, ψ₁ x = 0 := by
    have h := horth ∅ (Nat.zero_le d)
    rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at h
    exact (div_eq_zero_iff.1 h).resolve_right (by positivity)
  have hl1_split : ∑ x : BitString n, |ψ₁ x| =
      s + ∑ x : BitString n, (if f x = false then |ψ₁ x| else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    cases hfx : f x
    · simp
    · simp [abs_of_nonneg (htrue x hfx)]
  have hfalse_l1 : ∑ x : BitString n, (if f x = false then |ψ₁ x| else 0) = 1 - s := by
    linarith
  have hs_ge : 1 / 4 ≤ s := by
    have h1 : (1 / 3 : ℝ) * (1 - s) ≤ s := by
      have hnn : 0 ≤ ∑ x : BitString n, (if f x = false then |ψ₁ x| else 0) :=
        sum_nonneg fun x _ => by split_ifs <;> positivity
      have hmul : (1 / 3 : ℝ) * (1 - s) ≤ ε * (1 - s) := by
        rw [← hfalse_l1]
        exact mul_le_mul_of_nonneg_right hε hnn
      rw [hfalse_l1] at hcorr
      exact hmul.trans hcorr
    linarith
  have hs_pos : 0 < s := by linarith
  have hpos_sum : s + η = 1 / 2 := by
    have hpt (x : BitString n) :
        2 * ((if f x = true then ψ₁ x else 0) + (if f x = false then max (ψ₁ x) 0 else 0)) =
          |ψ₁ x| + ψ₁ x := by
      cases hfx : f x
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rcases le_total 0 (ψ₁ x) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h, abs_of_nonpos h]; ring
      · simp only [↓reduceIte, Bool.true_eq_false, add_zero]
        rw [abs_of_nonneg (htrue x hfx)]; ring
    have hsum2 : 2 * (s + η) = (∑ x : BitString n, |ψ₁ x|) + ∑ x : BitString n, ψ₁ x := by
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun x _ => hpt x
    rw [hl1, hsum_all, add_zero] at hsum2
    linarith
  have hη_nn : 0 ≤ η := sum_nonneg fun x _ => by split_ifs; exacts [le_max_right _ _, le_rfl]
  have hη_le_s : η ≤ s := by linarith
  let ψ₀ : BitString n → ℝ := fun x => if f x then -(η / s) * ψ₁ x else max (ψ₁ x) 0
  refine ⟨ψ₀, ?_, fun S hS => horth S (by omega), ?_, ?_, hs_pos⟩
  · intro S hS
    have hSe : S = ∅ := card_eq_zero.1 (by omega)
    subst hSe
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
    have hsum0 : ∑ x : BitString n, ψ₀ x * chi ℝ (∅ : Finset (Fin n)) x = 0 := by
      simp only [chi, prod_empty, mul_one]
      have hsplit : ∑ x : BitString n, ψ₀ x = -(η / s) * s + η := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        cases hfx : f x <;> simp [ψ₀, hfx]
      rw [hsplit]
      field_simp
      ring
    rw [hsum0, zero_div]
  · intro x hx
    refine ⟨htrue x hx, ?_⟩
    simp only [ψ₀, hx, ↓reduceIte, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hη_nn hs_pos.le),
      abs_of_nonneg (htrue x hx)]
    have hrat : η / s ≤ 1 := (div_le_one hs_pos).2 hη_le_s
    nlinarith [htrue x hx]
  · intro x hx
    simp [ψ₀, hx]

/-! ### Block-composed `OR_m ∘ f` and `NOR_m ∘ f`, and log-free hardness amplification -/

/-- The `m`-fold block disjunction `OR_m ∘ f` on `m * n` bits: `true` iff at least one of the `m`
disjoint `n`-bit blocks evaluates to `true` under `f`. -/
@[expose] def orComp (m : ℕ) {n : ℕ} (f : BooleanFunction n) : BooleanFunction (m * n) :=
  fun x => decide (∃ i : Fin m, f (fun j => x (finProdFinEquiv (i, j))) = true)

/-- The `m`-fold block joint denial `NOR_m ∘ f = ¬ (OR_m ∘ f)` on `m * n` bits: `true` iff every
one of the `m` disjoint `n`-bit blocks evaluates to `false` under `f`. -/
@[expose] def norComp (m : ℕ) {n : ℕ} (f : BooleanFunction n) : BooleanFunction (m * n) :=
  fun x => !orComp m f x

theorem norComp_eq_true_iff {m n : ℕ} {f : BooleanFunction n} {x : BitString (m * n)} :
    norComp m f x = true ↔ ∀ i : Fin m, f (fun j => x (finProdFinEquiv (i, j))) = false := by
  simp only [norComp, orComp, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
  exact forall_congr' fun i => by cases f fun j => x (finProdFinEquiv (i, j)) <;> decide

/-- Equivalence splitting `BitString (m * n)` into `m` disjoint `n`-bit blocks
`Fin m → BitString n` along `finProdFinEquiv`. -/
private def splitBlocksEquiv (m n : ℕ) : BitString (m * n) ≃ (Fin m → BitString n) where
  toFun x i j := x (finProdFinEquiv (i, j))
  invFun X p := X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  left_inv x := funext fun p => by
    change x (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)) = x p
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv X := funext fun i => funext fun j => by simp

/-- Block slice of `S : Finset (Fin (m * n))` in block `i : Fin m`. -/
private def blockSlice {m n : ℕ} (S : Finset (Fin (m * n))) (i : Fin m) : Finset (Fin n) :=
  univ.filter fun j : Fin n => finProdFinEquiv (i, j) ∈ S

/-- The cardinalities of the block slices of `S : Finset (Fin (m * n))` sum to `#S`. -/
private theorem sum_card_blockSlice {m n : ℕ} (S : Finset (Fin (m * n))) :
    ∑ i : Fin m, #(blockSlice S i) = #S := by
  have hbij : #S = #(S.image finProdFinEquiv.symm) :=
    (card_image_of_injective S finProdFinEquiv.symm.injective).symm
  rw [hbij]
  have hfib := card_eq_sum_card_fiberwise (s := S.image finProdFinEquiv.symm)
    (t := (univ : Finset (Fin m))) (f := Prod.fst) (fun _ _ => mem_univ _)
  rw [hfib]
  refine sum_congr rfl fun i _ => ?_
  refine card_bij (fun j _ => (i, j)) (fun j hj => ?_) (fun _ _ _ _ h => (Prod.mk.inj h).2)
    (fun p hp => ?_)
  · dsimp only [blockSlice] at hj
    rw [mem_filter] at hj ⊢
    exact ⟨mem_image.2 ⟨finProdFinEquiv (i, j), hj.2, Equiv.symm_apply_apply _ _⟩, rfl⟩
  · rw [mem_filter] at hp
    obtain ⟨u, huS, rfl⟩ := mem_image.1 hp.1
    refine ⟨(finProdFinEquiv.symm u).2, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · have h1 : (i, (finProdFinEquiv.symm u).2) = finProdFinEquiv.symm u :=
        Prod.ext hp.2.symm rfl
      rw [h1, Equiv.apply_symm_apply]
      exact huS
    · exact Prod.ext hp.2.symm rfl

/-- A Fourier character `chi ℝ S` on `BitString (m * n)` factors as the product of the per-block
characters `chi ℝ (blockSlice S i)`. -/
private theorem chi_eq_prod_blockSlice {m n : ℕ} (S : Finset (Fin (m * n)))
    (x : BitString (m * n)) :
    chi ℝ S x = ∏ i : Fin m, chi ℝ (blockSlice S i) (splitBlocksEquiv m n x i) := by
  simp only [chi_eq_prod_univ]
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  simp [blockSlice, splitBlocksEquiv]

/-- Product expectation of a tensor product of block functions against a character `chi ℝ S`. -/
private theorem sum_prod_mul_chi {m n : ℕ} (g : Fin m → BitString n → ℝ)
    (S : Finset (Fin (m * n))) :
    ∑ x : BitString (m * n),
        (∏ i : Fin m, g i (splitBlocksEquiv m n x i)) * chi ℝ S x =
      ∏ i : Fin m, ∑ y : BitString n, g i y * chi ℝ (blockSlice S i) y := by
  have h1 :
      ∑ x : BitString (m * n), (∏ i : Fin m, g i (splitBlocksEquiv m n x i)) * chi ℝ S x =
        ∑ X : Fin m → BitString n, ∏ i : Fin m, g i (X i) * chi ℝ (blockSlice S i) (X i) := by
    refine Fintype.sum_equiv (splitBlocksEquiv m n) _ _ fun x => ?_
    rw [chi_eq_prod_blockSlice, ← prod_mul_distrib]
  rw [h1, ← Fintype.prod_sum (fun i (y : BitString n) => g i y * chi ℝ (blockSlice S i) y)]

/-- If `a - b` is orthogonal to degree `< d₁`, then `a^⊗m - b^⊗m` is orthogonal to degree `< d₁`
on `BitString (m * n)`. -/
private theorem fourierCoeff_prod_sub_prod_eq_zero {m n d₁ : ℕ} {a b : BitString n → ℝ}
    (hab : ∀ S : Finset (Fin n), #S < d₁ → fourierCoeff (fun y => a y - b y) S = 0)
    (S : Finset (Fin (m * n))) (hS : #S < d₁) :
    fourierCoeff
      (fun x : BitString (m * n) =>
        (∏ i : Fin m, a (splitBlocksEquiv m n x i)) - ∏ i : Fin m, b (splitBlocksEquiv m n x i))
      S = 0 := by
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
  have hsub :
      ∑ x : BitString (m * n),
        ((∏ i : Fin m, a (splitBlocksEquiv m n x i)) -
          ∏ i : Fin m, b (splitBlocksEquiv m n x i)) * chi ℝ S x =
      (∏ i : Fin m, ∑ y : BitString n, a y * chi ℝ (blockSlice S i) y) -
      (∏ i : Fin m, ∑ y : BitString n, b y * chi ℝ (blockSlice S i) y) := by
    simp_rw [sub_mul, sum_sub_distrib, sum_prod_mul_chi]
  rw [hsub]
  have heq : ∀ i : Fin m,
      ∑ y : BitString n, a y * chi ℝ (blockSlice S i) y =
      ∑ y : BitString n, b y * chi ℝ (blockSlice S i) y := by
    intro i
    have hcard_i : #(blockSlice S i) < d₁ := by
      have hle : #(blockSlice S i) ≤ ∑ j : Fin m, #(blockSlice S j) :=
        single_le_sum (f := fun j : Fin m => #(blockSlice S j))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [sum_card_blockSlice] at hle
      omega
    have h0 := hab (blockSlice S i) hcard_i
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card] at h0
    have hcard : (Fintype.card (BitString n) : ℝ) ≠ 0 := by positivity
    have hdiff := (div_eq_zero_iff.1 h0).resolve_right hcard
    simp_rw [sub_mul, sum_sub_distrib] at hdiff
    linarith
  rw [prod_congr rfl fun i _ => heq i, sub_self, zero_div]

/-- If `σ` is orthogonal to degree `< d₀`, then `σ^⊗m` is orthogonal to degree `< m * d₀`. -/
private theorem fourierCoeff_prod_eq_zero_of_orth {m n d₀ : ℕ} {σ : BitString n → ℝ}
    (hσ : ∀ S : Finset (Fin n), #S < d₀ → fourierCoeff σ S = 0)
    (S : Finset (Fin (m * n))) (hS : #S < m * d₀) :
    fourierCoeff (fun x : BitString (m * n) => ∏ i : Fin m, σ (splitBlocksEquiv m n x i)) S =
      0 := by
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card, sum_prod_mul_chi]
  have hex : ∃ i : Fin m, #(blockSlice S i) < d₀ := by
    by_contra hall
    push Not at hall
    have hsum : m * d₀ ≤ ∑ i : Fin m, #(blockSlice S i) := by
      calc m * d₀ = ∑ _i : Fin m, d₀ := by simp
        _ ≤ ∑ i : Fin m, #(blockSlice S i) := sum_le_sum fun i _ => hall i
    rw [sum_card_blockSlice] at hsum
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have h0 := hσ (blockSlice S i₀) hi₀
  rw [fourierCoeff, Fintype.expect_eq_sum_div_card] at h0
  have hcard : (Fintype.card (BitString n) : ℝ) ≠ 0 := by positivity
  have hzero := (div_eq_zero_iff.1 h0).resolve_right hcard
  rw [prod_eq_zero (mem_univ i₀) hzero, zero_div]

/-- **Sherstov's explicit three-term threshold dual for `NOR_m ∘ f`** [Sherstov2018Breaking]:
given any `(d₀, d₁)`-dual pair `(ψ₀, ψ₁)` for `f` with `1 ≤ d₀` and `1 ≤ d₁`, for every `m ≥ 1`
the normalized three-term tensor polynomial `-(μ₀^⊗m - μ₁^⊗m + ψ₀^⊗m)` is an exact zero-error
threshold dual for `norComp m f` of pure high degree `≥ min (m * d₀) d₁` (i.e. orthogonal to all
monomials of degree `≤ min (m * d₀) d₁ - 1`). -/
theorem exists_thresholdDual_norComp {m n d₀ d₁ : ℕ} (hm : 1 ≤ m) (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁)
    {f : BooleanFunction n} {ψ₀ ψ₁ : BitString n → ℝ} (hdp : IsDualPair d₀ d₁ f ψ₀ ψ₁) :
    ∃ Φ : BitString (m * n) → ℝ, IsThresholdDual (min (m * d₀) d₁ - 1) (norComp m f) Φ := by
  obtain ⟨h0_orth, h1_orth, htrue, hfalse, hpos⟩ := hdp
  set μ₀ : BitString n → ℝ := fun y => max (-ψ₁ y) 0
  set μ₁ : BitString n → ℝ := fun y => max (ψ₁ y) 0
  have hμ_sub (y : BitString n) : μ₁ y - μ₀ y = ψ₁ y := by
    dsimp only [μ₀, μ₁]
    rcases le_total 0 (ψ₁ y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hμ₀_zero {y : BitString n} (hy : f y = true) : μ₀ y = 0 :=
    max_eq_right (by linarith [(htrue y hy).1])
  have hσ_abs_le (y : BitString n) : |ψ₀ y| ≤ μ₁ y := by
    cases hfy : f y
    · rw [hfalse y hfy, abs_of_nonneg (le_max_right _ _)]
    · simpa only [μ₁, max_eq_left (htrue y hfy).1] using (htrue y hfy).2
  have hμ₀_sum_pos : 0 < ∑ y : BitString n, μ₀ y := by
    have hsum1 : ∑ y : BitString n, ψ₁ y = 0 := by
      have h := h1_orth ∅ hd₁
      rw [fourierCoeff_empty, Fintype.expect_eq_sum_div_card] at h
      exact (div_eq_zero_iff.1 h).resolve_right (by positivity)
    have hdiff : ∑ y : BitString n, μ₁ y - ∑ y : BitString n, μ₀ y = 0 := by
      rw [← sum_sub_distrib]; simp_rw [hμ_sub, hsum1]
    have hle : ∑ y : BitString n, (if f y = true then ψ₁ y else 0) ≤ ∑ y : BitString n, μ₁ y :=
      sum_le_sum fun y _ => by cases f y <;> simp [μ₁]
    linarith
  let Ψ : BitString (m * n) → ℝ := fun x =>
    ((∏ i : Fin m, μ₁ (splitBlocksEquiv m n x i)) -
      (∏ i : Fin m, μ₀ (splitBlocksEquiv m n x i))) -
    (∏ i : Fin m, ψ₀ (splitBlocksEquiv m n x i))
  have hnor_false {x : BitString (m * n)} (hx : norComp m f x = false) :
      ∏ i : Fin m, μ₀ (splitBlocksEquiv m n x i) = 0 := by
    have hnot : ¬ ∀ i : Fin m, f (splitBlocksEquiv m n x i) = false := fun hall =>
      Bool.false_ne_true (hx ▸ norComp_eq_true_iff.2 hall)
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    exact prod_eq_zero (mem_univ i₀) (hμ₀_zero (Bool.eq_true_of_not_eq_false hi₀))
  have hnor_true {x : BitString (m * n)} (hx : norComp m f x = true) :
      Ψ x = -(∏ i : Fin m, μ₀ (splitBlocksEquiv m n x i)) := by
    have heq : ∏ i : Fin m, ψ₀ (splitBlocksEquiv m n x i) =
        ∏ i : Fin m, μ₁ (splitBlocksEquiv m n x i) :=
      prod_congr rfl fun i _ => hfalse _ (norComp_eq_true_iff.1 hx i)
    dsimp only [Ψ]
    rw [heq]
    ring
  refine exists_isThresholdDual_of_unnormalized (Ψ := Ψ) ?_ ?_ ?_
  · intro S hS
    have hmd1 : 1 ≤ min (m * d₀) d₁ := le_min (Nat.mul_pos hm hd₀) hd₁
    have hsub : fourierCoeff Ψ S =
        fourierCoeff (fun x => (∏ i, μ₁ (splitBlocksEquiv m n x i)) -
          ∏ i, μ₀ (splitBlocksEquiv m n x i)) S -
        fourierCoeff (fun x => ∏ i, ψ₀ (splitBlocksEquiv m n x i)) S := by
      simp only [fourierCoeff, Ψ, Fintype.expect_eq_sum_div_card, sub_mul, sum_sub_distrib, sub_div]
    rw [hsub, fourierCoeff_prod_sub_prod_eq_zero (d₁ := d₁)
        (fun T hT => by simpa only [funext hμ_sub] using h1_orth T hT) S (by omega),
      fourierCoeff_prod_eq_zero_of_orth h0_orth S (by omega), sub_self]
  · intro x
    cases hFx : norComp m f x
    · rw [signVal_false]
      have hprod_le : ∏ i : Fin m, ψ₀ (splitBlocksEquiv m n x i) ≤
          ∏ i : Fin m, μ₁ (splitBlocksEquiv m n x i) :=
        (le_abs_self _).trans <| by
          rw [abs_prod]
          exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hσ_abs_le _)
      dsimp only [Ψ]
      rw [hnor_false hFx]
      linarith
    · rw [signVal_true, hnor_true hFx]
      have hnn : 0 ≤ ∏ i : Fin m, μ₀ (splitBlocksEquiv m n x i) :=
        prod_nonneg fun i _ => le_max_right _ _
      linarith
  · have hsum_eq : (∑ y : BitString n, μ₀ y) ^ m =
        ∑ x : BitString (m * n), ∏ i : Fin m, μ₀ (splitBlocksEquiv m n x i) := by
      rw [Fintype.sum_equiv (splitBlocksEquiv m n) _ (fun X => ∏ i : Fin m, μ₀ (X i))
        (fun _ => rfl), ← Fintype.prod_sum (fun (_ : Fin m) (y : BitString n) => μ₀ y),
        prod_const, card_univ, Fintype.card_fin]
    refine (pow_pos hμ₀_sum_pos m).trans_le ?_
    rw [hsum_eq]
    refine sum_le_sum fun x _ => ?_
    cases hFx : norComp m f x
    · rw [hnor_false hFx]
      exact abs_nonneg _
    · rw [hnor_true hFx, abs_neg]
      exact le_abs_self _

/-- Threshold-degree lower bound for `norComp m f` from a `(d₀, d₁)`-dual pair of `f`. -/
theorem not_isPTF_norComp_of_isDualPair {m n d₀ d₁ : ℕ} (hm : 1 ≤ m) (hd₀ : 1 ≤ d₀)
    (hd₁ : 1 ≤ d₁) {f : BooleanFunction n} {ψ₀ ψ₁ : BitString n → ℝ}
    (hdp : IsDualPair d₀ d₁ f ψ₀ ψ₁) :
    ¬ IsPTF (min (m * d₀) d₁ - 1) (norComp m f) := by
  obtain ⟨Φ, hΦ⟩ := exists_thresholdDual_norComp hm hd₀ hd₁ hdp
  exact not_isPTF_of_isThresholdDual hΦ

/-- **Sherstov's log-free hardness amplification from one-sided approximate degree to threshold
degree** [Sherstov2018Breaking]: if `f` has no one-sided `1 / 3`-approximating polynomial of degree
at most `d`, then for every `m ≥ 1`, `norComp m f` admits an exact zero-error threshold dual of
pure high degree `≥ min m (d + 1)`. -/
theorem exists_thresholdDual_norComp_of_not_hasOneSidedApprox {m n d : ℕ} (hm : 1 ≤ m)
    {f : BooleanFunction n} (hnot : ¬ HasOneSidedApprox d (1 / 3) f) :
    ∃ Φ : BitString (m * n) → ℝ, IsThresholdDual (min m (d + 1) - 1) (norComp m f) Φ := by
  obtain ⟨ψ₁, hψ₁⟩ := exists_isOneSidedDual_of_not_hasOneSidedApprox (by norm_num) hnot
  obtain ⟨ψ₀, hdp⟩ := exists_isDualPair_of_isOneSidedDual le_rfl hψ₁
  simpa only [mul_one] using exists_thresholdDual_norComp hm le_rfl (Nat.succ_pos d) hdp

/-- **Sherstov's log-free hardness amplification for `OR_m ∘ f`** [Sherstov2018Breaking]: if `f`
has no one-sided `1 / 3`-approximating polynomial of degree at most `d`, then for every `m ≥ 1`,
no polynomial threshold function of degree `min m (d + 1) - 1` computes `orComp m f`. -/
theorem not_isPTF_orComp_of_not_hasOneSidedApprox {m n d : ℕ} (hm : 1 ≤ m)
    {f : BooleanFunction n} (hnot : ¬ HasOneSidedApprox d (1 / 3) f) :
    ¬ IsPTF (min m (d + 1) - 1) (orComp m f) := by
  intro hptf
  obtain ⟨Φ, hΦ⟩ := exists_thresholdDual_norComp_of_not_hasOneSidedApprox hm hnot
  have hnor : IsPTF (min m (d + 1) - 1) (norComp m f) := IsPTFOn.not hptf
  exact not_isPTF_of_isThresholdDual hΦ hnor

/-! ### Part 2: One-sided approximate degree lower bound for `elementDistinctness` -/

/-- Binary encoding of a table `f : Fin K → Fin N` into `K` blocks of `b` bits via `Nat.testBit`,
matching `Cslib.BitString.block` and `Cslib.Circuits.Boolean.elementDistinctness`. -/
private def embedFinVec {K N b : ℕ} (f : Fin K → Fin N) : BitString (K * b) :=
  fun p => (f (finProdFinEquiv.symm p).1).val.testBit (finProdFinEquiv.symm p).2.val

/-- Whenever `N ≤ 2 ^ b`, `elementDistinctness K b` accepts `embedFinVec f` iff `f` is injective.
-/
private theorem elementDistinctness_embedFinVec_iff {K N b : ℕ} (hNb : N ≤ 2 ^ b)
    (f : Fin K → Fin N) :
    Cslib.Circuits.Boolean.elementDistinctness K b (embedFinVec f) = true ↔
      Function.Injective f := by
  have hbits_inj : Function.Injective (fun y : Fin N => fun l : Fin b => y.val.testBit l.val) := by
    intro y₁ y₂ h
    refine Fin.ext (Nat.eq_of_testBit_eq fun t => ?_)
    by_cases ht : t < b
    · exact congrFun h ⟨t, ht⟩
    · have hbt : 2 ^ b ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (y₁.isLt.trans_le (hNb.trans hbt)),
        Nat.testBit_eq_false_of_lt (y₂.isLt.trans_le (hNb.trans hbt))]
  have hblock : ∀ i : Fin K,
      block (embedFinVec f) i = fun l : Fin b => (f i).val.testBit l.val := by
    intro i; funext l; simp [block, embedFinVec]
  rw [Cslib.Circuits.Boolean.elementDistinctness, decide_eq_true_iff]
  constructor
  · intro hinj i₁ i₂ h
    exact hinj (by rw [hblock, hblock, h])
  · intro hinj i₁ i₂ h
    rw [hblock, hblock] at h
    exact hinj (hbits_inj h)

/-- Any constant function on `Fin K → Fin N` (`0 < K`) is a degree-`d` indicator-product
polynomial. -/
private theorem isIndPolyMap_const {K N d : ℕ} (hK : 0 < K) (a : ℝ) :
    Cslib.Quantum.IsIndPolyMap d (fun _ : Fin K → Fin N => a) := by
  classical
  let xs₀ : Fin d → Fin K := fun _ => ⟨0, hK⟩
  refine ⟨fun u => if u.1 = xs₀ then a else 0, fun f => ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xs₀]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hprod : (∑ ys : Fin d → Fin N,
          ∏ j : Fin d, if f (xs₀ j) = ys j then (1 : ℝ) else 0) = 1 := by
      rw [← Fintype.prod_sum (fun (j : Fin d) (y : Fin N) =>
        if f (xs₀ j) = y then (1 : ℝ) else 0)]
      refine Finset.prod_eq_one fun j _ => by simp
    rw [hprod, mul_one]
  · intro x _ hx; simp [hx]
  · intro h; exact (h (mem_univ _)).elim

/-- Scalar multiplication preserves `Cslib.Quantum.IsIndPolyMap d`. -/
private theorem isIndPolyMap_smul {K N d : ℕ} {P : (Fin K → Fin N) → ℝ} (a : ℝ)
    (hP : Cslib.Quantum.IsIndPolyMap d P) : Cslib.Quantum.IsIndPolyMap d (fun f => a * P f) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨fun u => a * c u, fun f => ?_⟩
  dsimp only
  rw [hc f, Finset.mul_sum]
  exact sum_congr rfl fun u _ => by ring

/-- Pointwise addition preserves `Cslib.Quantum.IsIndPolyMap d`. -/
private theorem isIndPolyMap_add {K N d : ℕ} {P Q : (Fin K → Fin N) → ℝ}
    (hP : Cslib.Quantum.IsIndPolyMap d P) (hQ : Cslib.Quantum.IsIndPolyMap d Q) :
    Cslib.Quantum.IsIndPolyMap d (fun f => P f + Q f) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := hQ
  refine ⟨fun u => c₁ u + c₂ u, fun f => ?_⟩
  dsimp only
  rw [hc₁ f, hc₂ f, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- Finite sums preserve `Cslib.Quantum.IsIndPolyMap d`. -/
private theorem isIndPolyMap_sum {K N d : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin K → Fin N) → ℝ) (hP : ∀ i ∈ s, Cslib.Quantum.IsIndPolyMap d (P i)) :
    Cslib.Quantum.IsIndPolyMap d (fun f => ∑ i ∈ s, P i f) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, fun _ => by simp⟩
  | cons a s ha ih =>
    have haP := hP a (mem_cons_self a s)
    have hsP := ih fun i hi => hP i (mem_cons_of_mem hi)
    simpa only [Finset.sum_cons] using isIndPolyMap_add haP hsP

/-- Uniform expectations over finite index types preserve `Cslib.Quantum.IsIndPolyMap d`. -/
private theorem isIndPolyMap_expect {K N d : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → (Fin K → Fin N) → ℝ) (hP : ∀ i : ι, Cslib.Quantum.IsIndPolyMap d (P i)) :
    Cslib.Quantum.IsIndPolyMap d (fun f => 𝔼 i : ι, P i f) := by
  have hsum := isIndPolyMap_sum (Finset.univ : Finset ι) P (fun i _ => hP i)
  have hsmul := isIndPolyMap_smul ((Fintype.card ι : ℝ)⁻¹) hsum
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using hsmul

/-- Pre- and post-composition with permutations `π : Perm (Fin K)` and `σ : Perm (Fin N)` preserves
`Cslib.Quantum.IsIndPolyMap d`. -/
private theorem isIndPolyMap_comp_perm {K N d : ℕ} {P : (Fin K → Fin N) → ℝ}
    (hP : Cslib.Quantum.IsIndPolyMap d P) (π : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin N)) :
    Cslib.Quantum.IsIndPolyMap d (fun f => P (σ ∘ f ∘ π)) := by
  obtain ⟨c, hc⟩ := hP
  let e : ((Fin d → Fin K) × (Fin d → Fin N)) ≃ ((Fin d → Fin K) × (Fin d → Fin N)) :=
    Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (Fin d)) π)
      (Equiv.arrowCongr (Equiv.refl (Fin d)) σ.symm)
  refine ⟨fun u => c (e.symm u), fun f => ?_⟩
  dsimp only
  rw [hc (σ ∘ f ∘ π), ← Fintype.sum_equiv e
    (fun u => c u * ∏ j : Fin d, if (σ ∘ f ∘ π) (u.1 j) = u.2 j then (1 : ℝ) else 0)
    (fun u => c (e.symm u) * ∏ j : Fin d, if f (u.1 j) = u.2 j then (1 : ℝ) else 0)]
  intro u
  rw [e.symm_apply_apply]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have hiff : σ (f (π (u.1 j))) = u.2 j ↔ f (π (u.1 j)) = σ.symm (u.2 j) :=
    (Equiv.eq_symm_apply σ).symm
  have he1 : (e u).1 j = π (u.1 j) := rfl
  have he2 : (e u).2 j = σ.symm (u.2 j) := rfl
  simp only [Function.comp_apply, he1, he2, hiff]

/-- Pre-composition with any index map `h : Fin K → Fin M` preserves
`Cslib.Quantum.IsIndPolyMap d`. -/
private theorem isIndPolyMap_comp_fun {K M N d : ℕ} {P : (Fin K → Fin N) → ℝ}
    (hP : Cslib.Quantum.IsIndPolyMap d P) (h : Fin K → Fin M) :
    Cslib.Quantum.IsIndPolyMap d (fun g : Fin M → Fin N => P (g ∘ h)) := by
  classical
  obtain ⟨c, hc⟩ := hP
  have hterm : ∀ u : (Fin d → Fin K) × (Fin d → Fin N),
      Cslib.Quantum.IsIndPolyMap d (fun g : Fin M → Fin N =>
        c u * ∏ j : Fin d, if g (h (u.1 j)) = u.2 j then (1 : ℝ) else 0) := by
    intro u
    refine ⟨Pi.single (h ∘ u.1, u.2) (c u), fun g => ?_⟩
    simp [Pi.single_apply, Finset.sum_ite_eq']
  have hsum := isIndPolyMap_sum (Finset.univ : Finset ((Fin d → Fin K) × (Fin d → Fin N)))
    (fun u g => c u * ∏ j : Fin d, if g (h (u.1 j)) = u.2 j then (1 : ℝ) else 0)
    (fun u _ => hterm u)
  have heq : (fun g : Fin M → Fin N =>
      ∑ u, c u * ∏ j : Fin d, if g (h (u.1 j)) = u.2 j then (1 : ℝ) else 0) =
      fun g => P (g ∘ h) := funext fun g => (hc (g ∘ h)).symm
  rwa [heq] at hsum

/-- Pulling back a Boolean polynomial `p ∈ lowDegree ℝ (Fin (K * b)) d` (`0 < K`) along
`embedFinVec` yields a degree-`d` indicator-product polynomial on `Fin K → Fin N`. -/
private theorem isIndPolyMap_of_mem_lowDegree_embedFinVec {K N b d : ℕ} (hK : 0 < K)
    {p : BitString (K * b) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (K * b)) d) :
    Cslib.Quantum.IsIndPolyMap d (fun f : Fin K → Fin N => p (embedFinVec f)) := by
  classical
  have hchi : ∀ S : Finset (Fin (K * b)), #S ≤ d →
      Cslib.Quantum.IsIndPolyMap d (fun f : Fin K → Fin N => chi ℝ S (embedFinVec f)) := by
    intro S hS
    let k := #S
    let eS : Fin k ≃ {q : Fin (K * b) // q ∈ S} := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let xs : Fin d → Fin K := fun j =>
      if hj : j.val < k then (finProdFinEquiv.symm (eS ⟨j.val, hj⟩).val).1 else ⟨0, hK⟩
    let α : Fin d → Fin N → ℝ := fun j y =>
      if hj : j.val < k then
        (-1 : ℝ) ^ (y.val.testBit (finProdFinEquiv.symm (eS ⟨j.val, hj⟩).val).2.val).toNat
      else 1
    refine ⟨fun u => if u.1 = xs then ∏ j : Fin d, α j (u.2 j) else 0, fun f => ?_⟩
    have hchi_eq : chi ℝ S (embedFinVec f) = ∏ j : Fin d, α j (f (xs j)) := by
      rw [chi, ← Finset.prod_coe_sort S]
      have h1 : (∏ q : {q : Fin (K * b) // q ∈ S}, (-1 : ℝ) ^ (embedFinVec f q.val).toNat) =
          ∏ j : Fin k, (-1 : ℝ) ^ (embedFinVec f (eS j).val).toNat :=
        (Fintype.prod_equiv eS
          (fun j => (-1 : ℝ) ^ (embedFinVec f (eS j).val).toNat)
          (fun q : {q : Fin (K * b) // q ∈ S} => (-1 : ℝ) ^ (embedFinVec f q.val).toNat)
          (fun _ => rfl)).symm
      rw [h1]
      let Slt : Finset (Fin d) := Finset.univ.filter fun j : Fin d => j.val < k
      have hsplit : (∏ j : Fin d, α j (f (xs j))) = ∏ j ∈ Slt, α j (f (xs j)) := by
        rw [← Finset.prod_subset (Finset.subset_univ Slt)]
        intro j _ hj
        have hnot : ¬ j.val < k := by simpa [Slt] using hj
        simp [α, hnot]
      rw [hsplit]
      refine Finset.prod_bij (fun (j : Fin k) _ => ⟨j.val, lt_of_lt_of_le j.isLt hS⟩)
        (fun j _ => mem_filter.2 ⟨mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun j hj => ⟨⟨j.val, (mem_filter.1 hj).2⟩, mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp only [α, xs, embedFinVec, j.isLt, ↓reduceDIte])
    dsimp only
    rw [hchi_eq, Fintype.sum_prod_type, Finset.sum_eq_single xs]
    · simp only [↓reduceIte]
      have hdist : (∑ ys : Fin d → Fin N,
            (∏ j : Fin d, α j (ys j)) *
              ∏ j : Fin d, if f (xs j) = ys j then (1 : ℝ) else 0) =
          ∏ j : Fin d, ∑ y : Fin N, α j y * (if f (xs j) = y then (1 : ℝ) else 0) := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun ys _ => by rw [Finset.prod_mul_distrib]
      rw [hdist]
      refine prod_congr rfl fun j _ => by simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (mem_univ _)).elim
  have hp_exp : ∀ f : Fin K → Fin N,
      p (embedFinVec f) =
        ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin (K * b)) => #S ≤ d),
          fourierCoeff p S * chi ℝ S (embedFinVec f) := by
    intro f
    rw [← sum_fourierCoeff_mul_chi p (embedFinVec f)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    have hgt : d < #S := by
      have : ¬ #S ≤ d := by simpa using hS
      omega
    rw [(mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp) S hgt, zero_mul]
  have hsum := isIndPolyMap_sum (Finset.univ.filter fun S : Finset (Fin (K * b)) => #S ≤ d)
    (fun S f => fourierCoeff p S * chi ℝ S (embedFinVec f))
    (fun S hS => isIndPolyMap_smul (fourierCoeff p S) (hchi S (mem_filter.1 hS).2))
  simpa only [← hp_exp] using hsum

private theorem exists_perm_agree_on_embedding {n k : ℕ} (x y : Fin k ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin k, π (x j) = y j := by
  have hpos :
      0 < (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j : Fin k, π (x j) = y j).card := by
    have hcard :
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j : Fin k, π (x j) = y j).card =
          (n - k).factorial := by
      convert Equiv.Perm.card_filter_forall_embedding_eq x y <;> simp [Fintype.card_fin]
    rw [hcard]
    exact Nat.factorial_pos _
  obtain ⟨π, hπ⟩ := Finset.card_pos.1 hpos
  exact ⟨π, (mem_filter.1 hπ).2⟩

/-- For a `2`-to-`1` map `g : Fin N → Fin N` and an embedding `e₀ : Fin k ↪ Fin N` with `g ∘ e₀`
injective, the preimage of `g (range e₀)` has cardinality `2 * k`. -/
private theorem card_preimage_image_twoToOne {N k : ℕ} {g : Fin N → Fin N}
    (hg : Cslib.Quantum.IsTwoToOne g) {e₀ : Fin k ↪ Fin N} (he₀ : Function.Injective (g ∘ e₀)) :
    (Finset.univ.filter fun x : Fin N => g x ∈ Finset.univ.image (g ∘ e₀)).card = 2 * k := by
  classical
  let forbImg : Finset (Fin N) := Finset.univ.image (g ∘ e₀)
  let forbDom : Finset (Fin N) := Finset.univ.filter fun x : Fin N => g x ∈ forbImg
  rw [Finset.card_eq_sum_card_fiberwise (s := forbDom) (t := forbImg) (f := g)
    (fun _ hx => (mem_filter.1 hx).2)]
  have h2 : ∀ y ∈ forbImg, (forbDom.filter fun x => g x = y).card = 2 := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have hfilt : forbDom.filter (fun x => g x = g (e₀ i)) =
        Finset.univ.filter (fun x => g x = g (e₀ i)) := by
      ext x
      simp only [forbDom, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hgx
      rw [hgx]
      exact mem_image_of_mem (g ∘ e₀) (mem_univ i)
    dsimp only [Function.comp_apply]
    rw [hfilt]
    rcases hg (g (e₀ i)) with h0 | h2
    · have hpos : 0 < (Finset.univ.filter fun x => g x = g (e₀ i)).card :=
        card_pos.2 ⟨e₀ i, by simp⟩
      omega
    · exact h2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
    Finset.card_image_of_injective _ he₀, Finset.card_fin, mul_comm]

/-- Exact birthday-paradox embedding count for a `2`-to-`1` function `g : Fin N → Fin N`: the
number of embeddings `e : Fin k ↪ Fin N` for which `g ∘ e` is injective equals
`∏ j ∈ range k, (N - 2 * j)` whenever `2 * k ≤ N`. -/
private theorem card_injective_comp_twoToOne {N k : ℕ} {g : Fin N → Fin N}
    (hg : Cslib.Quantum.IsTwoToOne g) (hk : 2 * k ≤ N) :
    (Finset.univ.filter fun e : Fin k ↪ Fin N => Function.Injective (g ∘ e)).card =
      ∏ j ∈ range k, (N - 2 * j) := by
  classical
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter fun e : Fin 0 ↪ Fin N => Function.Injective (g ∘ e)) =
        Finset.univ := by
      ext e
      simp [Function.Injective]
    rw [h1, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_zero, prod_range_zero]
  | succ k ih =>
    rw [prod_range_succ, ← ih (by omega)]
    let S₁ : Finset (Fin (k + 1) ↪ Fin N) :=
      Finset.univ.filter fun e => Function.Injective (g ∘ e)
    let S₀ : Finset (Fin k ↪ Fin N) :=
      Finset.univ.filter fun e => Function.Injective (g ∘ e)
    let proj (e : Fin (k + 1) ↪ Fin N) : Fin k ↪ Fin N :=
      ⟨fun i => e i.castSucc, fun _ _ h => Fin.castSucc_injective k (e.injective h)⟩
    have hmaps : ∀ e ∈ S₁, proj e ∈ S₀ := fun e he =>
      mem_filter.2 ⟨mem_univ _, fun _ _ h => Fin.castSucc_injective k ((mem_filter.1 he).2 h)⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) hmaps]
    have hfiber : ∀ e₀ ∈ S₀, (S₁.filter fun e => proj e = e₀).card = N - 2 * k := by
      intro e₀ he₀
      have he₀_inj : Function.Injective (g ∘ e₀) := (mem_filter.1 he₀).2
      let forbDom : Finset (Fin N) :=
        Finset.univ.filter fun x : Fin N => g x ∈ Finset.univ.image (g ∘ e₀)
      have hgood_card : (Finset.univ.filter fun x : Fin N => x ∉ forbDom).card = N - 2 * k := by
        have hpart := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun x => x ∈ forbDom)
        have hdom : (Finset.univ.filter fun x : Fin N => x ∈ forbDom) = forbDom := by
          ext x
          simp
        rw [hdom, card_preimage_image_twoToOne hg he₀_inj, card_univ, Fintype.card_fin] at hpart
        omega
      rw [← hgood_card]
      refine Finset.card_bij (fun e _ => e (Fin.last k))
        (fun e he => by
          have he_inj : Function.Injective (g ∘ e) := (mem_filter.1 (mem_filter.1 he).1).2
          have hpe : proj e = e₀ := (mem_filter.1 he).2
          refine mem_filter.2 ⟨mem_univ _, fun hmem => ?_⟩
          obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 hmem).2
          have heq_proj : e i.castSucc = e₀ i := congrArg (fun f => f i) hpe
          exact Fin.castSucc_ne_last i
            (he_inj (by simp only [Function.comp_apply, heq_proj]; exact hi)))
        (fun e₁ he₁ e₂ he₂ hlast => Function.Embedding.ext fun i => Fin.lastCases hlast (fun j =>
          (congrArg (fun f => f j) (mem_filter.1 he₁).2).trans
            (congrArg (fun f => f j) (mem_filter.1 he₂).2).symm) i)
        (fun x hx => by
          have hgx_not : g x ∉ Finset.univ.image (g ∘ e₀) := fun h =>
            (mem_filter.1 hx).2 (mem_filter.2 ⟨mem_univ _, h⟩)
          let eFun : Fin (k + 1) → Fin N := Fin.snoc e₀ x
          have hge_inj : Function.Injective (g ∘ eFun) := by
            intro a b
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
            · exact fun _ => rfl
            · intro hab
              simp only [Function.comp_apply, eFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact absurd (hab ▸ mem_image_of_mem (g ∘ e₀) (mem_univ b')) hgx_not
            · intro hab
              simp only [Function.comp_apply, eFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact absurd (hab.symm ▸ mem_image_of_mem (g ∘ e₀) (mem_univ a')) hgx_not
            · intro hab
              simp only [Function.comp_apply, eFun, Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (he₀_inj hab)
          refine ⟨⟨eFun, fun _ _ h => hge_inj (congrArg g h)⟩,
            mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hge_inj⟩,
              Function.Embedding.ext fun j => by change eFun j.castSucc = e₀ j; simp [eFun]⟩,
            by change eFun (Fin.last k) = x; simp [eFun]⟩)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private theorem descFactorial_mul_sub_factorial (N K : ℕ) (hKN : K ≤ N) :
    N.descFactorial K * (N - K).factorial = N.factorial := by
  induction K with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    rw [hsub, Nat.factorial_succ] at h1
    rw [Nat.descFactorial_succ]
    nlinarith

private theorem exp_neg_fifteen_fourths_le_one_fifth : Real.exp (-(15 / 4 : ℝ)) ≤ 1 / 5 := by
  have hhalf : Real.exp (15 / 4 : ℝ) = (Real.exp (15 / 8 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hsq : (23 / 8 : ℝ) ^ 2 ≤ Real.exp (15 / 4 : ℝ) := by
    rw [hhalf]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (15 / 8 : ℝ)]) 2
  rw [Real.exp_neg, ← one_div, one_div_le (Real.exp_pos _) (by norm_num)]
  nlinarith

/-- Birthday-paradox collision-avoidance probability bound: for `t ≥ 2`, `K = 8 * t`,
`N = 8 * t ^ 2`, and a `2`-to-`1` function `g : Fin N → Fin N`, at most `1 / 5` of all
permutations `τ : Equiv.Perm (Fin N)` make `i ↦ g (τ (Fin.castLE _ i))` injective on `Fin K`. -/
private theorem card_perm_injective_comp_twoToOne_div_le {t : ℕ} (ht : 2 ≤ t)
    {g : Fin (8 * t ^ 2) → Fin (8 * t ^ 2)} (hg : Cslib.Quantum.IsTwoToOne g) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin (8 * t ^ 2)) =>
        Function.Injective (fun i : Fin (8 * t) =>
          g (τ (Fin.castLE (by nlinarith : 8 * t ≤ 8 * t ^ 2) i)))).card : ℝ) /
      ((8 * t ^ 2).factorial : ℝ) ≤ 1 / 5 := by
  classical
  let K : ℕ := 8 * t
  let N : ℕ := 8 * t ^ 2
  have hKN : K ≤ N := by
    dsimp only [K, N]
    nlinarith
  have h2KN : 2 * K ≤ N := by
    dsimp only [K, N]
    nlinarith
  let f₀ : Fin K ↪ Fin N := ⟨Fin.castLE hKN, Fin.castLE_injective hKN⟩
  let A : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun τ => Function.Injective (fun i : Fin K => g (τ (f₀ i)))
  let E_inj : Finset (Fin K ↪ Fin N) := Finset.univ.filter fun e => Function.Injective (g ∘ e)
  have hA_card : A.card = E_inj.card * (N - K).factorial := by
    let rest (τ : Equiv.Perm (Fin N)) : Fin K ↪ Fin N :=
      ⟨fun i => τ (f₀ i), τ.injective.comp f₀.injective⟩
    rw [Finset.card_eq_sum_card_fiberwise (s := A) (f := rest) (t := E_inj)
      (fun _ hτ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hτ).2⟩)]
    have hfib : ∀ e ∈ E_inj, (A.filter fun τ => rest τ = e).card = (N - K).factorial := by
      intro e he
      have heq : (A.filter fun τ => rest τ = e) =
          Finset.univ.filter fun τ : Equiv.Perm (Fin N) => ∀ i : Fin K, τ (f₀ i) = e i := by
        ext τ
        simp only [A, rest, mem_filter, mem_univ, true_and, Function.Embedding.ext_iff]
        refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun a b hab => ?_, h⟩⟩
        exact (mem_filter.1 he).2 (by simpa only [Function.comp_apply, h] using hab)
      rw [heq]
      convert Equiv.Perm.card_filter_forall_embedding_eq f₀ e <;> simp [Fintype.card_fin]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hratio_eq : (A.card : ℝ) / (N.factorial : ℝ) =
      ∏ j ∈ range K, (((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) := by
    rw [hA_card, card_injective_comp_twoToOne hg h2KN, ← descFactorial_mul_sub_factorial N K hKN,
      Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ (by exact_mod_cast (Nat.factorial_pos (N - K)).ne'),
      Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  have hterm_le : ∀ j ∈ range K,
      (((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) ≤ Real.exp (-(j : ℝ) / (N : ℝ)) := by
    intro j hj
    have hjK : j < K := mem_range.1 hj
    have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - j)
    have h2j' : ((N - 2 * j : ℕ) : ℝ) = ((N - j : ℕ) : ℝ) - (j : ℝ) := by
      have hnat : (N - 2 * j) + j = N - j := by omega
      cast_linarith
    have hfrac : (((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) =
        1 - (j : ℝ) / ((N - j : ℕ) : ℝ) := by
      rw [h2j', sub_div, div_self hNj_pos.ne']
    have hj_div : (j : ℝ) / (N : ℝ) ≤ (j : ℝ) / ((N - j : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg j) hNj_pos (by exact_mod_cast Nat.sub_le N j)
    calc (((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ))
        = 1 - (j : ℝ) / ((N - j : ℕ) : ℝ) := hfrac
      _ ≤ -(j : ℝ) / (N : ℝ) + 1 := by
          rw [neg_div]
          linarith
      _ ≤ Real.exp (-(j : ℝ) / (N : ℝ)) := Real.add_one_le_exp _
  have hprod_le : (∏ j ∈ range K, (((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ))) ≤
      Real.exp (-((∑ j ∈ range K, (j : ℝ)) / (N : ℝ))) := by
    calc (∏ j ∈ range K, (((N - 2 * j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)))
        ≤ ∏ j ∈ range K, Real.exp (-(j : ℝ) / (N : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm_le
      _ = Real.exp (∑ j ∈ range K, (-(j : ℝ) / (N : ℝ))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-((∑ j ∈ range K, (j : ℝ)) / (N : ℝ))) := by
          congr 1
          simp_rw [neg_div]
          rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  have hexp_arg : (15 / 4 : ℝ) ≤ (∑ j ∈ range K, (j : ℝ)) / (N : ℝ) := by
    have hnat : 2 * ∑ j ∈ range K, j = K * (K - 1) := by
      have := Finset.sum_range_id_mul_two K
      omega
    have hcast : (2 : ℝ) * ∑ j ∈ range K, (j : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
      have h1 : ((2 * ∑ j ∈ range K, j : ℕ) : ℝ) = ((K * (K - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K)] at h1
      simpa using h1
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [le_div_iff₀ hN_pos]
    have hKR : (K : ℝ) = 8 * (t : ℝ) := by
      dsimp only [K]
      push_cast
      ring
    have hNR : (N : ℝ) = 8 * (t : ℝ) ^ 2 := by
      dsimp only [N]
      push_cast
      ring
    rw [hKR] at hcast
    rw [hNR]
    nlinarith
  have hexp_le : Real.exp (-((∑ j ∈ range K, (j : ℝ)) / (N : ℝ))) ≤ 1 / 5 :=
    (Real.exp_le_exp.2 (show -((∑ j ∈ range K, (j : ℝ)) / (N : ℝ)) ≤ -(15 / 4 : ℝ) by
      linarith)).trans exp_neg_fifteen_fourths_le_one_fifth
  exact hratio_eq ▸ hprod_le.trans hexp_le

/-- **Parameterized birthday-paradox reduction from Element Distinctness to Collision**
[AaronsonShi2004], [Kutin2005], [BunThaler2015]: for `t ≥ 2`, `K = 8 * t`, `N = 8 * t ^ 2`, if a
degree-`d` indicator-product polynomial `qED : (Fin K → Fin N) → ℝ` takes value `1` on all
injective maps and lies in `[0, c]` on all non-injective maps with `c ≤ 7 / 12` (covering both
`c = 1 / 2` from one-sided `1 / 3`-approximation and `c = 4 / 7` from `2 / 5`-approximation), then
birthday-paradox subset averaging produces a `[0, 1]`-valued collision distinguisher forcing
`t ^ 2 ≤ 1200 * d ^ 3`. -/
private theorem le_mul_cube_of_isIndPolyMap_elementDistinctness {t d : ℕ} {c : ℝ}
    (ht : 2 ≤ t) (hc : c ≤ 7 / 12) {qED : (Fin (8 * t) → Fin (8 * t ^ 2)) → ℝ}
    (hq_poly : Cslib.Quantum.IsIndPolyMap d qED)
    (hq_inj : ∀ f, Function.Injective f → qED f = 1)
    (hq_noninj : ∀ f, ¬ Function.Injective f → qED f ∈ Set.Icc (0 : ℝ) c) :
    t ^ 2 ≤ 1200 * d ^ 3 := by
  classical
  let K : ℕ := 8 * t
  let N : ℕ := 8 * t ^ 2
  have hK_pos : 0 < K := by dsimp [K]; omega
  have hKN : K ≤ N := by dsimp [K, N]; nlinarith
  let f₀ : Fin K → Fin N := Fin.castLE hKN
  have hf₀_inj : Function.Injective f₀ := Fin.castLE_injective hKN
  have hqED_Icc : ∀ f : Fin K → Fin N, qED f ∈ Set.Icc (0 : ℝ) 1 := fun f => by
    by_cases hf : Function.Injective f
    · rw [hq_inj f hf]; exact ⟨by norm_num, le_rfl⟩
    · have hni := hq_noninj f hf; exact ⟨hni.1, by linarith [hni.2]⟩
  let Pcol : (Fin N → Fin N) → ℝ := fun g =>
    1 - 𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))
  have hPcol_poly : Cslib.Quantum.IsIndPolyMap d Pcol := by
    have hE_ind : Cslib.Quantum.IsIndPolyMap d
        (fun g : Fin N → Fin N => 𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))) :=
      isIndPolyMap_expect _ fun τ => isIndPolyMap_comp_fun hq_poly (fun i => τ (f₀ i))
    have hsub := isIndPolyMap_add (isIndPolyMap_const (lt_of_lt_of_le hK_pos hKN) 1)
      (isIndPolyMap_smul (-1) hE_ind)
    have heq : (fun g : Fin N → Fin N => (1 : ℝ) + -1 *
        𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))) = Pcol := by
      funext g; dsimp only [Pcol]; ring
    rwa [heq] at hsub
  have hPcol_Icc : ∀ g : Fin N → Fin N, Pcol g ∈ Set.Icc (0 : ℝ) 1 := fun g => by
    have h0 : (0 : ℝ) ≤ 𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i))) :=
      Finset.expect_nonneg fun τ _ => (hqED_Icc _).1
    have h1 : (𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))) ≤ 1 := by
      calc 𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))
          ≤ 𝔼 _τ : Equiv.Perm (Fin N), (1 : ℝ) := Finset.expect_le_expect fun τ _ => (hqED_Icc _).2
        _ = 1 := by simp only [Fintype.expect_const]
    exact ⟨by dsimp only [Pcol]; linarith, by dsimp only [Pcol]; linarith⟩
  have hPcol_inj : ∀ g : Fin N → Fin N, Function.Injective g → Pcol g ≤ 0 := fun g hg => by
    have hall : ∀ τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i))) = 1 := fun τ =>
      hq_inj _ (hg.comp (τ.injective.comp hf₀_inj))
    simp only [Pcol, hall, Fintype.expect_const, sub_self, le_rfl]
  have hPcol_two : ∀ g : Fin N → Fin N,
      Cslib.Quantum.IsTwoToOne g → (4 / 5 : ℝ) * (1 - c) ≤ Pcol g := by
    intro g hg
    let A : Finset (Equiv.Perm (Fin N)) :=
      Finset.univ.filter fun τ => Function.Injective (fun i : Fin K => g (τ (f₀ i)))
    have hq_le : ∀ τ : Equiv.Perm (Fin N),
        qED (fun i : Fin K => g (τ (f₀ i))) ≤ c + (if τ ∈ A then 1 - c else 0) := by
      intro τ
      by_cases hτ : τ ∈ A
      · rw [ite_eq_left hτ, hq_inj _ (mem_filter.1 hτ).2]
        linarith
      · rw [ite_eq_right hτ, add_zero]
        exact (hq_noninj _ (by simpa only [A, mem_filter, mem_univ, true_and] using hτ)).2
    have hE_le : (𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))) ≤
        c + (1 - c) * ((A.card : ℝ) / (N.factorial : ℝ)) := by
      calc 𝔼 τ : Equiv.Perm (Fin N), qED (fun i : Fin K => g (τ (f₀ i)))
          ≤ 𝔼 τ : Equiv.Perm (Fin N), (c + if τ ∈ A then 1 - c else 0) :=
            Finset.expect_le_expect fun τ _ => hq_le τ
        _ = c + (1 - c) * ((A.card : ℝ) / (N.factorial : ℝ)) := by
            rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin,
              sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hfac_ne : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
            field_simp [hfac_ne]
    have hratio_le : (A.card : ℝ) / (N.factorial : ℝ) ≤ 1 / 5 :=
      card_perm_injective_comp_twoToOne_div_le ht hg
    dsimp only [Pcol]
    nlinarith
  have hN_le := Cslib.Quantum.collision_isIndPoly_lower_bound ⟨4 * t ^ 2, by dsimp [N]; ring⟩
    hPcol_poly hPcol_Icc (a := 0) (b := (4 / 5 : ℝ) * (1 - c)) (by linarith) hPcol_inj hPcol_two
  dsimp only [N] at hN_le
  omega

/-- **Orbit-average one-sided degree reduction for `elementDistinctness`**: for `t ≥ 2`,
`K = 8 * t`, `N = 8 * t ^ 2 ≤ 2 ^ b`, and `0 ≤ ε ≤ 7 / 17`, any `p ∈ lowDegree ℝ (Fin (K * b)) d`
whose `S_K × S_N`-orbit average on injective tables is at least `1` while `|p y| ≤ ε` on all
`false` inputs of `elementDistinctness K b` satisfies `t ^ 2 ≤ 1200 * d ^ 3`. -/
private theorem le_mul_cube_of_orbitAvg_elementDistinctness {t b d : ℕ} {ε : ℝ}
    (ht : 2 ≤ t) (hNb : 8 * t ^ 2 ≤ 2 ^ b) (hε0 : 0 ≤ ε) (hε : ε ≤ 7 / 17)
    {p : BitString (8 * t * b) → ℝ} (hp_deg : p ∈ lowDegree ℝ (Fin (8 * t * b)) d)
    (hp_avg : 1 ≤ 𝔼 π : Equiv.Perm (Fin (8 * t)), 𝔼 σ : Equiv.Perm (Fin (8 * t ^ 2)),
      p (embedFinVec (σ ∘ Fin.castLE (by nlinarith : 8 * t ≤ 8 * t ^ 2) ∘ π)))
    (hp_false : ∀ y, Cslib.Circuits.Boolean.elementDistinctness (8 * t) b y = false → |p y| ≤ ε) :
    t ^ 2 ≤ 1200 * d ^ 3 := by
  classical
  let K : ℕ := 8 * t
  let N : ℕ := 8 * t ^ 2
  have hK_pos : 0 < K := by dsimp [K]; omega
  have hKN : K ≤ N := by dsimp [K, N]; nlinarith
  let pBar : (Fin K → Fin N) → ℝ := fun f =>
    𝔼 π : Equiv.Perm (Fin K), 𝔼 σ : Equiv.Perm (Fin N), p (embedFinVec (σ ∘ f ∘ π))
  have hpBar_perm : ∀ (f : Fin K → Fin N) (σ₀ : Equiv.Perm (Fin N)), pBar (σ₀ ∘ f) = pBar f := by
    intro f σ₀
    dsimp only [pBar]
    refine Finset.expect_congr rfl fun π _ => ?_
    rw [← Fintype.expect_equiv (Equiv.mulRight σ₀⁻¹)
      (fun σ => p (embedFinVec (((Equiv.mulRight σ₀⁻¹ σ : Equiv.Perm (Fin N)) : Fin N → Fin N) ∘
        (σ₀ ∘ f) ∘ π)))
      (fun σ => p (embedFinVec (σ ∘ (σ₀ ∘ f) ∘ π))) (fun _ => rfl)]
    refine Finset.expect_congr rfl fun σ _ => ?_
    congr 2; funext i; simp [Function.comp]
  let f₀ : Fin K → Fin N := Fin.castLE hKN
  have hf₀_inj : Function.Injective f₀ := Fin.castLE_injective hKN
  set C : ℝ := pBar f₀
  have hC_ge_one : 1 ≤ C := hp_avg
  have hC_pos : 0 < C := by linarith
  have hpBar_inj : ∀ f : Fin K → Fin N, Function.Injective f → pBar f = C := by
    intro f hf
    obtain ⟨σ₀, hσ₀⟩ :=
      exists_perm_agree_on_embedding (⟨f₀, hf₀_inj⟩ : Fin K ↪ Fin N) ⟨f, hf⟩
    have hcomp : σ₀ ∘ f₀ = f := funext fun i => hσ₀ i
    rw [← hcomp, hpBar_perm]
  have hpBar_noninj : ∀ f : Fin K → Fin N, ¬ Function.Injective f → |pBar f| ≤ ε := by
    intro f hf
    have hpt : ∀ (π : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin N)),
        |p (embedFinVec (σ ∘ f ∘ π))| ≤ ε := by
      intro π σ
      have hni : ¬ Function.Injective (σ ∘ f ∘ π) := by
        intro hinj; apply hf
        intro a b hab
        have h1 : (σ ∘ f ∘ π) (π.symm a) = (σ ∘ f ∘ π) (π.symm b) := by simp [Function.comp, hab]
        exact π.symm.injective (hinj h1)
      have hfalse : Cslib.Circuits.Boolean.elementDistinctness K b
          (embedFinVec (σ ∘ f ∘ π)) = false := by
        cases hval : Cslib.Circuits.Boolean.elementDistinctness K b (embedFinVec (σ ∘ f ∘ π))
        · rfl
        · exfalso; exact hni ((elementDistinctness_embedFinVec_iff hNb _).1 hval)
      exact hp_false _ hfalse
    dsimp only [pBar]
    calc |𝔼 π : Equiv.Perm (Fin K), 𝔼 σ : Equiv.Perm (Fin N), p (embedFinVec (σ ∘ f ∘ π))|
        ≤ 𝔼 π : Equiv.Perm (Fin K), |𝔼 σ : Equiv.Perm (Fin N), p (embedFinVec (σ ∘ f ∘ π))| :=
          abs_expect_le _ _
      _ ≤ 𝔼 π : Equiv.Perm (Fin K), 𝔼 σ : Equiv.Perm (Fin N), |p (embedFinVec (σ ∘ f ∘ π))| :=
          Finset.expect_le_expect fun π _ => abs_expect_le _ _
      _ ≤ 𝔼 _π : Equiv.Perm (Fin K), 𝔼 _σ : Equiv.Perm (Fin N), ε :=
          Finset.expect_le_expect fun π _ => Finset.expect_le_expect fun σ _ => hpt π σ
      _ = ε := by simp
  have h1ε_pos : 0 < 1 + ε := by linarith
  let qED : (Fin K → Fin N) → ℝ := fun f => (1 + ε)⁻¹ * (pBar f / C + ε)
  have hqED_poly : Cslib.Quantum.IsIndPolyMap d qED := by
    have hp_ind : Cslib.Quantum.IsIndPolyMap d (fun f : Fin K → Fin N => p (embedFinVec f)) :=
      isIndPolyMap_of_mem_lowDegree_embedFinVec hK_pos hp_deg
    have hpBar_ind : Cslib.Quantum.IsIndPolyMap d pBar :=
      isIndPolyMap_expect _ fun π => isIndPolyMap_expect _ fun σ =>
        isIndPolyMap_comp_perm hp_ind π σ
    have h1 : Cslib.Quantum.IsIndPolyMap d
        (fun f : Fin K → Fin N => (1 + ε)⁻¹ * (C⁻¹ * pBar f)) :=
      isIndPolyMap_smul (1 + ε)⁻¹ (isIndPolyMap_smul C⁻¹ hpBar_ind)
    have h2 : Cslib.Quantum.IsIndPolyMap d (fun _ : Fin K → Fin N => (1 + ε)⁻¹ * ε) :=
      isIndPolyMap_const hK_pos ((1 + ε)⁻¹ * ε)
    have hadd := isIndPolyMap_add h1 h2
    have heq : (fun f : Fin K → Fin N => (1 + ε)⁻¹ * (C⁻¹ * pBar f) + (1 + ε)⁻¹ * ε) = qED := by
      funext f; dsimp only [qED]; ring
    rwa [heq] at hadd
  have hqED_inj : ∀ f : Fin K → Fin N, Function.Injective f → qED f = 1 := by
    intro f hf
    simp only [qED, hpBar_inj f hf, div_self hC_pos.ne', inv_mul_cancel₀ h1ε_pos.ne']
  have hqED_noninj : ∀ f : Fin K → Fin N, ¬ Function.Injective f →
      qED f ∈ Set.Icc (0 : ℝ) (2 * ε / (1 + ε)) := by
    intro f hf
    have hle_div : |pBar f / C| ≤ ε := by
      rw [abs_div, abs_of_pos hC_pos]
      exact (div_le_self (abs_nonneg _) hC_ge_one).trans (hpBar_noninj f hf)
    have hbounds := abs_le.1 hle_div
    dsimp only [qED]
    refine ⟨mul_nonneg (inv_nonneg.2 h1ε_pos.le) (by linarith), ?_⟩
    calc (1 + ε)⁻¹ * (pBar f / C + ε)
        ≤ (1 + ε)⁻¹ * (2 * ε) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 h1ε_pos.le)
      _ = 2 * ε / (1 + ε) := by ring
  have hc_le : 2 * ε / (1 + ε) ≤ 7 / 12 := by
    rw [div_le_iff₀ h1ε_pos]
    linarith
  exact le_mul_cube_of_isIndPolyMap_elementDistinctness ht hc_le hqED_poly hqED_inj hqED_noninj

/-- **One-sided approximate degree lower bound for `elementDistinctness`** [AaronsonShi2004],
[Kutin2005], [BunThaler2015]: for every `t ≥ 2`, any one-sided `1 / 3`-approximating polynomial
of degree `d` for `elementDistinctness (8 * t) (Nat.clog 2 (8 * t ^ 2))` satisfies
`t ^ 2 ≤ 1200 * d ^ 3` (i.e. `d = Ω(t ^ (2 / 3)) = Ω((n / log n) ^ (2 / 3))`). -/
theorem le_mul_cube_of_hasOneSidedApprox_elementDistinctness {t d : ℕ} (ht : 2 ≤ t)
    (h : HasOneSidedApprox d (1 / 3)
      (Cslib.Circuits.Boolean.elementDistinctness (8 * t) (Nat.clog 2 (8 * t ^ 2)))) :
    t ^ 2 ≤ 1200 * d ^ 3 := by
  obtain ⟨p, hp_deg, hp_true, hp_false⟩ := h
  have hNb : 8 * t ^ 2 ≤ 2 ^ Nat.clog 2 (8 * t ^ 2) := Nat.le_pow_clog (by decide : 1 < 2) _
  have hKN : 8 * t ≤ 8 * t ^ 2 := by nlinarith
  have havg : 1 ≤ 𝔼 π : Equiv.Perm (Fin (8 * t)), 𝔼 σ : Equiv.Perm (Fin (8 * t ^ 2)),
      p (embedFinVec (σ ∘ Fin.castLE hKN ∘ π)) := by
    calc (1 : ℝ)
        = 𝔼 _π : Equiv.Perm (Fin (8 * t)), 𝔼 _σ : Equiv.Perm (Fin (8 * t ^ 2)), (1 : ℝ) := by simp
      _ ≤ 𝔼 π : Equiv.Perm (Fin (8 * t)), 𝔼 σ : Equiv.Perm (Fin (8 * t ^ 2)),
            p (embedFinVec (σ ∘ Fin.castLE hKN ∘ π)) :=
          Finset.expect_le_expect fun π _ => Finset.expect_le_expect fun σ _ =>
            hp_true _ ((elementDistinctness_embedFinVec_iff hNb _).2
              (σ.injective.comp ((Fin.castLE_injective hKN).comp π.injective)))
  exact le_mul_cube_of_orbitAvg_elementDistinctness ht hNb (by norm_num) (by norm_num)
    hp_deg havg hp_false

/-- Strict contrapositive of `le_mul_cube_of_hasOneSidedApprox_elementDistinctness`. -/
theorem not_hasOneSidedApprox_elementDistinctness {t d : ℕ} (ht : 2 ≤ t)
    (hd : 1200 * d ^ 3 < t ^ 2) :
    ¬ HasOneSidedApprox d (1 / 3)
      (Cslib.Circuits.Boolean.elementDistinctness (8 * t) (Nat.clog 2 (8 * t ^ 2))) :=
  fun h => by linarith [le_mul_cube_of_hasOneSidedApprox_elementDistinctness ht h]

/-- Cube-parameterized `elementDistinctness` one-sided approximate degree lower bound:
for every `r ≥ 1`, `elementDistinctness (320 * r ^ 3) (Nat.clog 2 (12800 * r ^ 6))` has no
one-sided `1 / 3`-approximating polynomial of degree `r ^ 2`. -/
theorem not_hasOneSidedApprox_elementDistinctness_cube {r : ℕ} (hr : 1 ≤ r) :
    ¬ HasOneSidedApprox (r ^ 2) (1 / 3)
      (Cslib.Circuits.Boolean.elementDistinctness
        (320 * r ^ 3) (Nat.clog 2 (12800 * r ^ 6))) := by
  have ht : 2 ≤ 40 * r ^ 3 := by
    have : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr
    omega
  have hd : 1200 * (r ^ 2) ^ 3 < (40 * r ^ 3) ^ 2 := by
    have hr6 : 1 ≤ r ^ 6 := Nat.one_le_pow 6 r hr
    have hL : 1200 * (r ^ 2) ^ 3 = 1200 * r ^ 6 := by ring
    have hR : (40 * r ^ 3) ^ 2 = 1600 * r ^ 6 := by ring
    omega
  have h1 : 8 * (40 * r ^ 3) = 320 * r ^ 3 := by ring
  have h2 : 8 * (40 * r ^ 3) ^ 2 = 12800 * r ^ 6 := by ring
  have h := not_hasOneSidedApprox_elementDistinctness ht hd
  rw [h1, h2] at h
  exact h

/-! ### Part 3: Breaking the Minsky–Papert barrier for depth-3 `AC⁰` -/

/-- Number of inner blocks (`320 * r ^ 3`) in each element-distinctness instance of `bmpFunc r`. -/
@[expose] def bmpBlocks (r : ℕ) : ℕ := 320 * r ^ 3

/-- Bit width (`⌈log₂ (12800 * r ^ 6)⌉`) of each block in `bmpFunc r`. -/
@[expose] def bmpBitWidth (r : ℕ) : ℕ := Nat.clog 2 (12800 * r ^ 6)

/-- Outer `OR` fan-in (`r ^ 2 + 1`) of `bmpFunc r`. -/
@[expose] def bmpOuterFanIn (r : ℕ) : ℕ := r ^ 2 + 1

/-- Total input bit length `(r ^ 2 + 1) * (320 * r ^ 3 * ⌈log₂ (12800 * r ^ 6)⌉)` of `bmpFunc r`,
growing as `Θ(r ^ 5 * log r)`. -/
@[expose] def bmpInputLen (r : ℕ) : ℕ := bmpOuterFanIn r * (bmpBlocks r * bmpBitWidth r)

/-- Explicit polynomial-size depth-3 `AC⁰` variant
`OR_{r^2 + 1} ∘ ED_{320 r^3, ⌈log₂(12800 r^6)⌉}` (not read-once) on `Θ(r ^ 5 * log r)` bits,
achieving threshold degree `Ω((n / log n) ^ (2 / 5))` and breaking Minsky–Papert's
`Ω(n ^ (1 / 3))` barrier via Sherstov's hardness amplification [Sherstov2018Breaking] (this is
the polynomial-size `OR ∘ ED` variant rather than the paper's iterative depth-`k` size-`n`
read-once `NOR`-tree headline `Ω(n ^ ((k - 1) / (2 k - 1)))`; see `## Scope`). -/
@[expose] def bmpFunc (r : ℕ) : BooleanFunction (bmpInputLen r) :=
  orComp (bmpOuterFanIn r)
    (Cslib.Circuits.Boolean.elementDistinctness (bmpBlocks r) (bmpBitWidth r))

/-- Bit-encoded slice function for `bmpLang`: equals `bmpFunc r` at length `bmpInputLen r`
(`r ≥ 1`) and `false` at all other lengths. -/
@[expose] noncomputable def bmpSlice (n : ℕ) : BitString n → Bool :=
  open Classical in
  if h : ∃ r : ℕ, 1 ≤ r ∧ bmpInputLen r = n then
    fun x => bmpFunc (Nat.find h) (fun i => x (Fin.cast (Nat.find_spec h).2 i))
  else fun _ => false

/-- The explicit depth-3 `AC⁰` language whose slices at lengths `bmpInputLen r` (`r ≥ 1`) are
`bmpFunc r`. -/
@[expose] noncomputable def bmpLang : Language Bool :=
  Language.ofSlices bmpSlice

private theorem bmpBitWidth_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ bmpBitWidth r := by
  have hr6 : 1 ≤ r ^ 6 := Nat.one_le_pow 6 r hr
  have hgt : 1 < 12800 * r ^ 6 := by omega
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by simpa using hgt)

/-- `bmpInputLen` is strictly increasing on positive parameters `r ≥ 1`. -/
private theorem bmpInputLen_strictMono_of_pos {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (h : r₁ < r₂) :
    bmpInputLen r₁ < bmpInputLen r₂ := by
  have h1 : bmpOuterFanIn r₁ < bmpOuterFanIn r₂ := by
    dsimp [bmpOuterFanIn]; nlinarith
  have h2 : bmpBlocks r₁ < bmpBlocks r₂ := by
    dsimp [bmpBlocks]
    have hpow : r₁ ^ 3 < r₂ ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
    omega
  have h3 : bmpBitWidth r₁ ≤ bmpBitWidth r₂ := by
    dsimp [bmpBitWidth]
    refine Nat.clog_mono_right 2 ?_
    have hpow : r₁ ^ 6 ≤ r₂ ^ 6 := Nat.pow_le_pow_left h.le 6
    omega
  have hb₁ : 1 ≤ bmpBitWidth r₁ := bmpBitWidth_pos hr₁
  have hblk₁ : 1 ≤ bmpBlocks r₁ := by
    dsimp [bmpBlocks]; have : 1 ≤ r₁ ^ 3 := Nat.one_le_pow 3 r₁ hr₁; omega
  have hinner : bmpBlocks r₁ * bmpBitWidth r₁ < bmpBlocks r₂ * bmpBitWidth r₂ :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (by omega))
      (Nat.mul_le_mul_left _ h3)
  have hout₁ : 1 ≤ bmpOuterFanIn r₁ := by dsimp [bmpOuterFanIn]; omega
  dsimp [bmpInputLen]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hblk₁ hb₁))
    (Nat.mul_le_mul_left _ hinner.le)

/-- At every positive parameter `r ≥ 1`, `bmpLang.slice (bmpInputLen r)` equals `bmpFunc r`. -/
theorem bmpLang_slice_eq {r : ℕ} (hr : 1 ≤ r) :
    bmpLang.slice (bmpInputLen r) = bmpFunc r := by
  classical
  rw [bmpLang, Language.slice_ofSlices, bmpSlice]
  have hex : ∃ r' : ℕ, 1 ≤ r' ∧ bmpInputLen r' = bmpInputLen r := ⟨r, hr, rfl⟩
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have hreq : Nat.find hex = r := by
    rcases lt_trichotomy (Nat.find hex) r with hlt | heq | hgt
    · exact absurd hspec.2 (ne_of_lt (bmpInputLen_strictMono_of_pos hspec.1 hlt))
    · exact heq
    · exact absurd hspec.2.symm (ne_of_lt (bmpInputLen_strictMono_of_pos hr hgt))
  have hcast_eq : ∀ (r' : ℕ) (hc : bmpInputLen r' = bmpInputLen r), r' = r →
      (fun x : BitString (bmpInputLen r) => bmpFunc r' fun i => x (Fin.cast hc i)) =
        bmpFunc r := by
    rintro r' hc rfl; rfl
  exact hcast_eq (Nat.find hex) hspec.2 hreq

/-- Exact zero-error threshold dual for `bmpFunc r` at degree `r ^ 2` (`r ≥ 1`). -/
theorem exists_thresholdDual_bmpFunc {r : ℕ} (hr : 1 ≤ r) :
    ∃ Φ : BitString (bmpInputLen r) → ℝ, IsThresholdDual (r ^ 2) (bmpFunc r) Φ := by
  dsimp only [bmpInputLen]
  have hm : 1 ≤ bmpOuterFanIn r := by dsimp [bmpOuterFanIn]; omega
  have hnot : ¬ HasOneSidedApprox (r ^ 2) (1 / 3)
      (Cslib.Circuits.Boolean.elementDistinctness (bmpBlocks r) (bmpBitWidth r)) :=
    not_hasOneSidedApprox_elementDistinctness_cube hr
  obtain ⟨Φ, hΦ_orth, hΦ_l1, hΦ_sign⟩ :=
    exists_thresholdDual_norComp_of_not_hasOneSidedApprox hm hnot
  have hmin : min (bmpOuterFanIn r) (r ^ 2 + 1) - 1 = r ^ 2 := by
    dsimp [bmpOuterFanIn]; omega
  rw [hmin] at hΦ_orth
  refine ⟨fun x => -Φ x, ?_, ?_, ?_⟩
  · intro S hS
    have hneg : fourierCoeff (fun x => -Φ x) S = -fourierCoeff Φ S := by
      have h := fourierCoeff_const_mul (-1 : ℝ) Φ S
      simpa using h
    rw [hneg, hΦ_orth S hS, neg_zero]
  · simpa only [abs_neg] using hΦ_l1
  · intro x
    have h1 := hΦ_sign x
    have hnot_eq : norComp (bmpOuterFanIn r)
        (Cslib.Circuits.Boolean.elementDistinctness (bmpBlocks r) (bmpBitWidth r)) x =
        !(bmpFunc r x) := rfl
    rw [hnot_eq, signVal_not] at h1
    linarith

/-- **Threshold-degree lower bound for `bmpFunc r`**
[Sherstov2018Breaking]: for every `r ≥ 1`, no polynomial threshold
function of degree at most `r ^ 2` computes `bmpFunc r` (on `Θ(r ^ 5 * log r)` bits, giving
`deg_±(bmpFunc r) > r ^ 2 = Ω((n / log n) ^ (2 / 5))`). -/
theorem not_isPTF_bmpFunc {r : ℕ} (hr : 1 ≤ r) : ¬ IsPTF (r ^ 2) (bmpFunc r) := by
  obtain ⟨Φ, hΦ⟩ := exists_thresholdDual_bmpFunc hr
  exact not_isPTF_of_isThresholdDual hΦ

/-- Positive (`pos = true`) or negated (`pos = false`) input literal circuit over
`Cslib.Circuits.Boolean.Unbounded.signature`. -/
private def litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1 :=
  if pos then Cslib.Circuits.Circuit.wiring _ (fun _ => idx)
  else Cslib.Circuits.Circuit.oneGate (σ := Cslib.Circuits.Boolean.Unbounded.signature) .not
    (fun _ => idx)

/-- Evaluating `litCircuit idx pos` on `z` checks `z idx = pos`. -/
private theorem eval_litCircuit {n : ℕ} (idx : Fin n) (pos : Bool) (z : BitString n) :
    (litCircuit idx pos).eval Cslib.Circuits.Boolean.Unbounded.interpretation z 0 =
      decide (z idx = pos) := by
  cases pos <;> cases h : z idx <;> simp [litCircuit, h]

/-- Every input literal circuit has AND/OR depth `0`. -/
private theorem depthWith_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 0 := by
  cases pos
  · simp [litCircuit]
  · exact (Cslib.Circuits.Circuit.depthWith_le_iff _ _).2 fun _ => by simp [litCircuit]

/-- Every input literal circuit has total gate depth at most `1`. -/
private theorem depth_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).depth ≤ 1 := by
  cases pos
  · simp [litCircuit]
  · simp only [litCircuit, ↓reduceIte]
    exact (Cslib.Circuits.Circuit.depth_le_iff _).2 fun _ => by simp

/-- Every input literal circuit has size at most `1`. -/
private theorem size_litCircuit_le {n : ℕ} (idx : Fin n) (pos : Bool) :
    (litCircuit idx pos).size ≤ 1 := by
  cases pos <;> simp [litCircuit]

/-- Depth, AND/OR depth, and size bounds for composing a single unbounded-fan-in gate `op` over a
parallel tuple `Circuit.pi cs` of single-output subcircuits. -/
private theorem oneGate_comp_pi_bounds {n D₁ D₂ B : ℕ}
    (op : Cslib.Circuits.Boolean.Unbounded.Op)
    (cs : Fin op.arity → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1)
    (h1 : ∀ j, (cs j).depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ D₁)
    (h2 : ∀ j, (cs j).depth ≤ D₂) (h3 : ∀ j, (cs j).size ≤ B) :
    let G := (Cslib.Circuits.Circuit.oneGate (σ := Cslib.Circuits.Boolean.Unbounded.signature) op
      id).comp (Cslib.Circuits.Circuit.pi cs)
    G.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤
        Cslib.Circuits.Boolean.Unbounded.andOrCost op + D₁ ∧
      G.depth ≤ 1 + D₂ ∧
      G.size ≤ op.arity * B + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Cslib.Circuits.Circuit.depthWith_comp_le _ _ _).trans ?_
    rw [Cslib.Circuits.Circuit.depthWith_oneGate]
    exact Nat.add_le_add_left (Cslib.Circuits.Circuit.depthWith_pi_le _ cs h1) _
  · refine (Cslib.Circuits.Circuit.depth_comp_le _ _).trans ?_
    rw [Cslib.Circuits.Circuit.depth_oneGate]
    exact Nat.add_le_add_left (Cslib.Circuits.Circuit.depth_pi_le cs h2) 1
  · simp only [Cslib.Circuits.Circuit.size_comp, Cslib.Circuits.Circuit.size_oneGate,
      Cslib.Circuits.Circuit.size_pi]
    have hsum : ∑ j : Fin op.arity, (cs j).size ≤ ∑ _j : Fin op.arity, B :=
      sum_le_sum fun j _ => h3 j
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega

/-- Depth-2 `AND ∘ OR` unbounded fan-in circuit for `elementDistinctness K b` read through an
arbitrary wire map `wire : Fin K → Fin b → Fin n`, of size at most
`K ^ 2 * 2 ^ b * (2 * b + 1) + 1`. -/
private theorem exists_depth_two_circuit_elementDistinctness {n K b : ℕ}
    (wire : Fin K → Fin b → Fin n) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1,
      (∀ x : BitString n,
        C.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0 = true ↔
          Cslib.Circuits.Boolean.elementDistinctness K b
            (fun p => x (wire (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) = true) ∧
      C.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 2 ∧
      C.depth ≤ 3 ∧
      C.size ≤ K ^ 2 * 2 ^ b * (2 * b + 1) + 1 := by
  classical
  let clauseLits (i j : Fin K) (v : BitString b) :
      Fin (b + b) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1 :=
    fun t =>
      if ht : t.val < b then litCircuit (wire i ⟨t.val, ht⟩) (!(v ⟨t.val, ht⟩))
      else litCircuit (wire j ⟨t.val - b, by omega⟩) (!(v ⟨t.val - b, by omega⟩))
  let clauseC (i j : Fin K) (v : BitString b) :
      Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1 :=
    (Cslib.Circuits.Circuit.oneGate (σ := Cslib.Circuits.Boolean.Unbounded.signature)
      (.or (b + b)) id).comp (Cslib.Circuits.Circuit.pi (clauseLits i j v))
  let PairIdx := {p : Fin K × Fin K // p.1 ≠ p.2} × BitString b
  set midCard := Fintype.card PairIdx
  let eMid : Fin midCard ≃ PairIdx := (Fintype.equivFin PairIdx).symm
  let edC : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1 :=
    (Cslib.Circuits.Circuit.oneGate (σ := Cslib.Circuits.Boolean.Unbounded.signature)
      (.and midCard) id).comp
      (Cslib.Circuits.Circuit.pi fun t => clauseC (eMid t).1.val.1 (eMid t).1.val.2 (eMid t).2)
  have hclause_eval (i j : Fin K) (v : BitString b) (x : BitString n) :
      (clauseC i j v).eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0 = true ↔
        (∃ l : Fin b, x (wire i l) ≠ v l) ∨ (∃ l : Fin b, x (wire j l) ≠ v l) := by
    simp only [clauseC, Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_oneGate,
      Cslib.Circuits.Boolean.Unbounded.interpretation_or, Cslib.Circuits.Circuit.eval_pi, id,
      decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht⟩
      dsimp only [clauseLits] at ht
      by_cases htb : t.val < b
      · simp only [htb, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq] at ht
        left
        refine ⟨⟨t.val, htb⟩, ?_⟩
        cases hv : v ⟨t.val, htb⟩ <;> simp_all
      · simp only [htb, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq] at ht
        right
        refine ⟨⟨t.val - b, by omega⟩, ?_⟩
        cases hv : v ⟨t.val - b, by omega⟩ <;> simp_all
    · rintro (⟨l, hl⟩ | ⟨l, hl⟩)
      · refine ⟨⟨l.val, by omega⟩, ?_⟩
        simp only [clauseLits, l.isLt, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq]
        cases hv : v l <;> cases hx : x (wire i l) <;> simp_all
      · refine ⟨⟨b + l.val, by omega⟩, ?_⟩
        have hnot : ¬ b + l.val < b := by omega
        simp only [clauseLits, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, eval_litCircuit,
          decide_eq_true_eq]
        cases hv : v l <;> cases hx : x (wire j l) <;> simp_all
  have hclause_b (i j v) := oneGate_comp_pi_bounds (.or (b + b)) (clauseLits i j v)
    (fun t => by dsimp only [clauseLits]; split_ifs <;> exact depthWith_litCircuit_le _ _)
    (fun t => by dsimp only [clauseLits]; split_ifs <;> exact depth_litCircuit_le _ _)
    (fun t => by dsimp only [clauseLits]; split_ifs <;> exact size_litCircuit_le _ _)
  have hmid_le : midCard ≤ K ^ 2 * 2 ^ b := by
    dsimp only [midCard, PairIdx]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hsub : Fintype.card {p : Fin K × Fin K // p.1 ≠ p.2} ≤ K ^ 2 :=
      (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq])
    exact Nat.mul_le_mul_right (2 ^ b) hsub
  have hed_b := oneGate_comp_pi_bounds (.and midCard)
    (fun t => clauseC (eMid t).1.val.1 (eMid t).1.val.2 (eMid t).2)
    (D₁ := 1) (D₂ := 2) (B := 2 * b + 1)
    (fun t => (hclause_b _ _ _).1.trans (by simp [Cslib.Circuits.Boolean.Unbounded.andOrCost_or]))
    (fun t => (hclause_b _ _ _).2.1)
    (fun t => (hclause_b _ _ _).2.2.trans (by change (b + b) * 1 + 1 ≤ 2 * b + 1; omega))
  refine ⟨edC, fun x => ?_,
    hed_b.1.trans (by simp [Cslib.Circuits.Boolean.Unbounded.andOrCost_and]),
    hed_b.2.1,
    hed_b.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hmid_le) 1)⟩
  simp only [edC, Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_oneGate,
    Cslib.Circuits.Boolean.Unbounded.interpretation_and, Cslib.Circuits.Circuit.eval_pi, id,
    decide_eq_true_eq, hclause_eval, Cslib.Circuits.Boolean.elementDistinctness]
  constructor
  · intro hall i j hij
    by_contra hne
    have hmem := hall (eMid.symm (⟨(i, j), hne⟩, fun l => x (wire i l)))
    rw [Equiv.apply_symm_apply] at hmem
    rcases hmem with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact hl rfl
    · have hbl := congrFun hij l
      simp only [block, Equiv.symm_apply_apply] at hbl
      exact hl hbl.symm
  · intro hinj t
    by_contra hboth
    push Not at hboth
    exact (eMid t).1.property (hinj (funext fun l => by
      simp only [block, Equiv.symm_apply_apply]
      rw [hboth.1 l, hboth.2 l]))

/-- **Explicit polynomial-size depth-3 `OR ∘ AND ∘ OR` circuit for `bmpFunc r`**:
for every `r ≥ 1`, `bmpFunc r` is computed by an unbounded fan-in circuit over
`Cslib.Circuits.Boolean.Unbounded.signature` of AND/OR depth at most `3`, total gate depth
(counting negations) at most `4`, and size at most `4 * (bmpInputLen r) ^ 4 + 1`. -/
theorem exists_depth_three_circuit_bmpFunc {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (bmpInputLen r) 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single (bmpFunc r)) ∧
      C.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 4 * (bmpInputLen r) ^ 4 + 1 := by
  classical
  set m := bmpOuterFanIn r
  set K := bmpBlocks r
  set b := bmpBitWidth r
  set n := bmpInputLen r
  have hb_pos : 1 ≤ b := bmpBitWidth_pos hr
  have hK_pos : 1 ≤ K := by
    have : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr
    dsimp [K, bmpBlocks]
    omega
  have hm_pos : 1 ≤ m := by dsimp [m, bmpOuterFanIn]; omega
  choose edC hed_eval hed_dw hed_d hed_sz using fun a : Fin m =>
    exists_depth_two_circuit_elementDistinctness (n := n) (K := K) (b := b)
      fun i l => finProdFinEquiv (a, finProdFinEquiv (i, l))
  have h2b_le : 2 ^ b ≤ K ^ 2 := by
    have hpred : 2 ^ (b - 1) < 12800 * r ^ 6 :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).1 (Nat.sub_lt hb_pos one_pos)
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
    have hKsq : K ^ 2 = 102400 * r ^ 6 := by dsimp [K, bmpBlocks]; ring
    omega
  have hC_b := oneGate_comp_pi_bounds (.or m) edC hed_dw hed_d fun a =>
    (hed_sz a).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (by
        calc K ^ 2 * 2 ^ b ≤ K ^ 2 * K ^ 2 := Nat.mul_le_mul_left _ h2b_le
          _ = K ^ 4 := by ring)) 1)
  let C := (Cslib.Circuits.Circuit.oneGate (σ := Cslib.Circuits.Boolean.Unbounded.signature)
    (.or m) id).comp (Cslib.Circuits.Circuit.pi edC)
  refine ⟨C, fun x => funext fun o => ?_,
    hC_b.1.trans (by simp [Cslib.Circuits.Boolean.Unbounded.andOrCost_or]), hC_b.2.1, ?_⟩
  · rw [Subsingleton.elim o 0, Cslib.Circuits.single_apply, Bool.eq_iff_iff]
    simp only [C, Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_oneGate,
      Cslib.Circuits.Boolean.Unbounded.interpretation_or, Cslib.Circuits.Circuit.eval_pi, id,
      decide_eq_true_eq, hed_eval, bmpFunc, orComp, Prod.mk.eta, Equiv.apply_symm_apply, K, b]
    exact Iff.rfl
  · have hK_le_n : K ≤ n := by
      rw [show n = K * (m * b) by dsimp [n, bmpInputLen]; ring]
      exact Nat.le_mul_of_pos_right K (Nat.mul_pos hm_pos hb_pos)
    have hm_le_n : m ≤ n := Nat.le_mul_of_pos_right m (Nat.mul_pos hK_pos hb_pos)
    have hterm1 : m * (K ^ 4 * (2 * b + 1)) ≤ 3 * n ^ 4 := by
      calc m * (K ^ 4 * (2 * b + 1))
          ≤ m * (K ^ 4 * (3 * b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = 3 * n * K ^ 3 := by dsimp [n, bmpInputLen]; ring
        _ ≤ 3 * n * n ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK_le_n 3)
        _ = 3 * n ^ 4 := by ring
    have hterm2 : m ≤ n ^ 4 := hm_le_n.trans (Nat.le_self_pow (by norm_num) n)
    calc C.size ≤ m * (K ^ 4 * (2 * b + 1) + 1) + 1 := hC_b.2.2
      _ = m * (K ^ 4 * (2 * b + 1)) + m + 1 := by ring
      _ ≤ 3 * n ^ 4 + n ^ 4 + 1 := by omega
      _ = 4 * n ^ 4 + 1 := by ring

private theorem exists_depth_three_circuit_bmpFunc_cast {r n : ℕ} (hr : 1 ≤ r)
    (hlen : bmpInputLen r = n) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single fun x => bmpFunc r (fun i => x (Fin.cast hlen i))) ∧
      C.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 4 * n ^ 4 + 1 := by
  subst hlen
  exact exists_depth_three_circuit_bmpFunc hr

private theorem exists_depth_three_circuit_bmpSlice (n : ℕ) :
    ∃ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1,
      C.Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single (bmpLang.slice n)) ∧
      C.depthWith Cslib.Circuits.Boolean.Unbounded.andOrCost ≤ 3 ∧
      C.depth ≤ 4 ∧
      C.size ≤ 4 * n ^ 4 + 1 := by
  classical
  rw [bmpLang, Language.slice_ofSlices, bmpSlice]
  by_cases h : ∃ r : ℕ, 1 ≤ r ∧ bmpInputLen r = n
  · rw [dite_eq_left h]
    exact exists_depth_three_circuit_bmpFunc_cast (Nat.find_spec h).1 (Nat.find_spec h).2
  · rw [dite_eq_right h]
    refine ⟨Cslib.Circuits.Boolean.Unbounded.constCircuit (Cslib.Circuits.Signature.Hom.id _) false,
      fun x => funext fun o => ?_, ?_,
      (Cslib.Circuits.Boolean.Unbounded.depth_constCircuit_le
        (φ := Cslib.Circuits.Signature.Hom.id _) false).trans (by omega),
      (Cslib.Circuits.Boolean.Unbounded.size_constCircuit
        (φ := Cslib.Circuits.Signature.Hom.id _) false).le.trans (Nat.le_add_left 1 (4 * n ^ 4))⟩
    · rw [Cslib.Circuits.Boolean.Unbounded.eval_constCircuit]; rfl
    · simp only [Cslib.Circuits.Boolean.Unbounded.constCircuit, Cslib.Circuits.Circuit.mapOp_id,
        Cslib.Circuits.Circuit.depthWith_oneGate, Cslib.Circuits.Boolean.Unbounded.andOrCost_or]
      omega

/-- `bmpLang` is decided by polynomial-size unbounded fan-in circuits of AND/OR depth at most `3`
(`bmpLang ∈ AC0Depth 3`). -/
theorem bmpLang_mem_AC0Depth_three : bmpLang ∈ Cslib.Circuits.Boolean.AC0Depth 3 :=
  ⟨fun n => 4 * n ^ 4 + 1, by fun_prop, fun n =>
    let ⟨C, hcomp, hdw, _, hsz⟩ := exists_depth_three_circuit_bmpSlice n
    ⟨C, hcomp, hdw, hsz⟩⟩

/-- `bmpLang` is decided by polynomial-size unbounded fan-in circuits of gate depth at most `4`
(counting input negations, `bmpLang ∈ AC0GateDepth 4`). -/
theorem bmpLang_mem_AC0GateDepth_four : bmpLang ∈ Cslib.Circuits.Boolean.AC0GateDepth 4 :=
  ⟨fun n => 4 * n ^ 4 + 1, by fun_prop, fun n =>
    let ⟨C, hcomp, _, hd, hsz⟩ := exists_depth_three_circuit_bmpSlice n
    ⟨C, hcomp, hd, hsz⟩⟩

/-- `bmpLang` lies in `AC⁰` (`bmpLang ∈ AC0`). -/
theorem bmpLang_mem_AC0 : bmpLang ∈ Cslib.Circuits.Boolean.AC0 :=
  Cslib.Circuits.Boolean.AC0GateDepth_subset_AC0 4 bmpLang_mem_AC0GateDepth_four

/-- If `D (bmpInputLen r) ≤ r ^ 2` for some `r ≥ 1`, then `bmpLang` is not computed by
degree-`D n` polynomial threshold functions. -/
theorem not_forall_isPTF_bmpLang {D : ℕ → ℕ}
    (hD : ∃ r : ℕ, 1 ≤ r ∧ D (bmpInputLen r) ≤ r ^ 2) :
    ¬ ∀ n, IsPTF (D n) (bmpLang.slice n) := by
  intro hall
  obtain ⟨r, hr, hDr⟩ := hD
  have hslice := hall (bmpInputLen r)
  rw [bmpLang_slice_eq hr] at hslice
  obtain ⟨p, hp, hpos⟩ := hslice
  refine not_isPTF_bmpFunc hr ⟨p, fun S hS => hp S ?_, hpos⟩
  intro hmem
  exact hS (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hmem).2.trans hDr⟩)

private theorem le_bmpInputLen {r : ℕ} (hr : 1 ≤ r) : r ≤ bmpInputLen r := by
  have h1 : r ≤ bmpOuterFanIn r := by
    have : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr
    dsimp [bmpOuterFanIn]
    nlinarith
  have h2 : 1 ≤ bmpBlocks r * bmpBitWidth r :=
    Nat.mul_pos (by
      have : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr
      dsimp [bmpBlocks]
      omega) (bmpBitWidth_pos hr)
  exact h1.trans (Nat.le_mul_of_pos_right _ h2)

/-- Dyadic-scale upper bound on `bmpInputLen`: at `r = 2 ^ (q * (2 * m))` with
`1280 * (6 * q + 14) ≤ m`, we have `bmpInputLen r ≤ 2 ^ ((5 * q + 1) * (2 * m))`. -/
private theorem bmpInputLen_two_pow_le {q m : ℕ}
    (hmA : 1280 * (6 * q + 14) ≤ m) :
    bmpInputLen (2 ^ (q * (2 * m))) ≤ 2 ^ ((5 * q + 1) * (2 * m)) := by
  set u := 2 * m
  set s := q * u
  set r := 2 ^ s
  have hr : 1 ≤ r := Nat.one_le_pow s 2 (by norm_num)
  have hbit_le : bmpBitWidth r ≤ 6 * s + 14 := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 ?_
    have hpow : r ^ 6 = 2 ^ (6 * s) := by
      dsimp [r]
      rw [← pow_mul, mul_comm]
    rw [hpow, pow_add, mul_comm (2 ^ (6 * s))]
    exact Nat.mul_le_mul_right _ (by decide : 12800 ≤ 2 ^ 14)
  have hlin_le : 640 * (6 * s + 14) ≤ 2 ^ u := by
    have hsq : (m + 1) ^ 2 ≤ 2 ^ u := by
      rw [show u = m * 2 by dsimp [u]; ring, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self 2
    have hstep1 : 640 * (6 * s + 14) ≤ 1280 * (6 * q + 14) * m := by
      dsimp [s, u]
      nlinarith
    have hstep2 : 1280 * (6 * q + 14) * m ≤ m * m := Nat.mul_le_mul_right m hmA
    nlinarith
  have hout_le : bmpOuterFanIn r ≤ 2 * r ^ 2 := by
    have : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr
    dsimp [bmpOuterFanIn]
    omega
  have hpow5 : r ^ 2 * r ^ 3 = 2 ^ (5 * q * u) := by
    dsimp [r, s]
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  calc bmpInputLen r
      = bmpOuterFanIn r * (320 * r ^ 3 * bmpBitWidth r) := rfl
    _ ≤ (2 * r ^ 2) * (320 * r ^ 3 * (6 * s + 14)) :=
        Nat.mul_le_mul hout_le (Nat.mul_le_mul_left _ hbit_le)
    _ = 640 * (6 * s + 14) * (r ^ 2 * r ^ 3) := by ring
    _ ≤ 2 ^ u * 2 ^ (5 * q * u) := Nat.mul_le_mul hlin_le (le_of_eq hpow5)
    _ = 2 ^ ((5 * q + 1) * u) := by
        rw [← pow_add]
        congr 1
        ring

/-- **Breaking every `O(n ^ α)` threshold-degree bound for `α < 2 / 5`**
[Sherstov2018Breaking]: for every exponent `α < 2 / 5` and constant `C > 0`,
no polynomial threshold function family of degree `D n ≤ C * n ^ α` (for all large `n`) computes
the depth-3 `AC⁰` language `bmpLang ∈ AC0Depth 3`. -/
theorem not_forall_isPTF_bmpLang_of_lt_two_fifths {α C : ℝ} (hα : α < 2 / 5) (hC : 0 < C)
    {D : ℕ → ℕ} (hD : ∃ N : ℕ, ∀ n ≥ N, (D n : ℝ) ≤ C * (n : ℝ) ^ α) :
    ¬ ∀ n, IsPTF (D n) (bmpLang.slice n) := by
  obtain ⟨N, hN⟩ := hD
  by_cases hα0 : α ≤ 0
  · set r : ℕ := max (max N 1) (Nat.ceil C + 1)
    have hr : 1 ≤ r := le_trans (le_max_right N 1) (le_max_left _ _)
    have hrN : N ≤ r := le_trans (le_max_left N 1) (le_max_left _ _)
    have hn_ge_r : r ≤ bmpInputLen r := le_bmpInputLen hr
    have hDr := hN (bmpInputLen r) (hrN.trans hn_ge_r)
    have hrpow_le : ((bmpInputLen r : ℕ) : ℝ) ^ α ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hr.trans hn_ge_r)) hα0
    have hC_le : C ≤ (r : ℝ) :=
      (Nat.le_ceil C).trans (by exact_mod_cast (by omega : Nat.ceil C ≤ r))
    have hr_le_sq : (r : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_self_pow (by norm_num) r)
    exact not_forall_isPTF_bmpLang ⟨r, hr, by
      exact_mod_cast (by nlinarith : (D (bmpInputLen r) : ℝ) ≤ (r ^ 2 : ℕ))⟩
  · push Not at hα0
    obtain ⟨q₀, hq₀⟩ := exists_nat_gt (α / (2 - 5 * α))
    set q : ℕ := max q₀ 1
    have hq_pos : 1 ≤ q := le_max_right _ _
    have hγ_pos : 0 < 2 * (q : ℝ) - α * (5 * (q : ℝ) + 1) := by
      have hq_gt : α / (2 - 5 * α) < (q : ℝ) :=
        lt_of_lt_of_le hq₀ (by exact_mod_cast le_max_left _ _)
      have hmul : α < (q : ℝ) * (2 - 5 * α) := (div_lt_iff₀ (by linarith)).1 hq_gt
      linarith
    set γ : ℝ := 2 * (q : ℝ) - α * (5 * (q : ℝ) + 1)
    obtain ⟨t₀, ht₀⟩ := exists_nat_gt (1 / γ)
    set t : ℕ := max t₀ 1
    have ht_ge : 1 ≤ (t : ℝ) * γ :=
      ((div_lt_iff₀ hγ_pos).1 (lt_of_lt_of_le ht₀ (by exact_mod_cast le_max_left _ _))).le
    set m : ℕ := max (max (1280 * (6 * q + 14)) 1) (max N (t * (Nat.ceil C + 1)))
    have hmA : 1280 * (6 * q + 14) ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hmN : N ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmC : t * (Nat.ceil C + 1) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    set u : ℕ := 2 * m
    set r : ℕ := 2 ^ (q * u)
    have hr : 1 ≤ r := Nat.one_le_pow (q * u) 2 (by norm_num)
    have hlen_le : bmpInputLen r ≤ 2 ^ ((5 * q + 1) * u) := bmpInputLen_two_pow_le hmA
    have hn_ge_N : N ≤ bmpInputLen r := by
      have hmu : m ≤ q * u := by dsimp [u]; nlinarith
      exact hmN.trans ((hmu.trans Nat.lt_two_pow_self.le).trans (le_bmpInputLen hr))
    have hC_le_pow : C ≤ (2 : ℝ) ^ (γ * (u : ℝ)) := by
      have h1 : (t : ℝ) * ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast (hmC.trans (by omega : m ≤ u))
      have h2 : ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ ((Nat.ceil C + 1 : ℕ) : ℝ) * ((t : ℝ) * γ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht_ge (Nat.cast_nonneg _)
      have h3 : (t : ℝ) * ((Nat.ceil C + 1 : ℕ) : ℝ) * γ ≤ (u : ℝ) * γ :=
        mul_le_mul_of_nonneg_right h1 hγ_pos.le
      have h2R : ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil C + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil C + 1)).le
      rw [Nat.cast_add, Nat.cast_one] at h2R
      calc C ≤ (2 : ℝ) ^ (Nat.ceil C + 1) := by linarith [Nat.le_ceil C]
        _ = (2 : ℝ) ^ ((Nat.ceil C + 1 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (γ * (u : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlenR : ((bmpInputLen r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((5 * q + 1) * u : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hlen_le
    have hrpow : ((bmpInputLen r : ℕ) : ℝ) ^ α ≤ (2 : ℝ) ^ ((((5 * q + 1) * u : ℕ) : ℝ) * α) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hlenR hα0.le).trans_eq
        (Real.rpow_mul (by norm_num) _ _).symm
    have hr2_eq : ((r ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (q : ℝ) * (u : ℝ)) := by
      have hnat : r ^ 2 = 2 ^ (2 * q * u) := by
        dsimp [r]
        rw [← pow_mul]
        congr 1
        ring
      rw [hnat, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    have hDr_le : (D (bmpInputLen r) : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
      calc (D (bmpInputLen r) : ℝ)
          ≤ C * ((bmpInputLen r : ℕ) : ℝ) ^ α := hN (bmpInputLen r) hn_ge_N
        _ ≤ (2 : ℝ) ^ (γ * (u : ℝ)) * (2 : ℝ) ^ ((((5 * q + 1) * u : ℕ) : ℝ) * α) :=
            mul_le_mul hC_le_pow hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = (2 : ℝ) ^ (γ * (u : ℝ) + (((5 * q + 1) * u : ℕ) : ℝ) * α) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (2 * (q : ℝ) * (u : ℝ)) := by
            congr 1
            dsimp [γ]
            push_cast
            ring
        _ = ((r ^ 2 : ℕ) : ℝ) := hr2_eq.symm
    exact not_forall_isPTF_bmpLang ⟨r, hr, by exact_mod_cast hDr_le⟩

/-- **Shattering the Minsky–Papert `Ω(n ^ (1 / 3))` barrier for constant-depth circuits**
[Sherstov2018Breaking]: no degree-`O(n ^ (1 / 3))` polynomial threshold
function family computes the depth-3 `AC⁰` language `bmpLang ∈ AC0Depth 3`. -/
theorem not_forall_isPTF_bmpLang_one_third {C : ℝ} (hC : 0 < C) {D : ℕ → ℕ}
    (hD : ∃ N : ℕ, ∀ n ≥ N, (D n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ ∀ n, IsPTF (D n) (bmpLang.slice n) :=
  not_forall_isPTF_bmpLang_of_lt_two_fifths (by norm_num) hC hD

/-! ### Part 4: Pattern-matrix discrepancy, `PP^{cc}`, and randomized communication lifting -/

/-- **Threshold-dual pattern-matrix discrepancy lifting**
[Sherstov2018Breaking], [Sherstov2011PatternMatrix]: if `Φ` is a zero-error
threshold dual of degree `d` for `f : BooleanFunction n`, then under the `ℓ¹`-normalized pattern
distribution `ν = absPMF (patternMatrix n k Φ)` (`k ≥ 1`), the communication problem
`patternFun n k f` has discrepancy at most `1 / √(k ^ (d + 1))`. -/
theorem exists_discrepancy_patternFun_le_of_thresholdDual {n k d : ℕ} (hk : 1 ≤ k)
    {f : BooleanFunction n} {Φ : BitString n → ℝ} (hΦ : IsThresholdDual d f Φ) :
    ∃ ν : PMF ((Fin n → Fin k → Bool) × ((Fin n → Fin k) × (Fin n → Bool))),
      Cslib.Communication.discrepancy ν (Cslib.Communication.patternFun n k f) ≤
        1 / √((k : ℝ) ^ (d + 1)) :=
  Cslib.Communication.exists_discrepancy_patternFun_le_of_signed_dual hk hΦ.1 hΦ.2.1 hΦ.2.2

/-- **Exponentially small `2 ^ (-Ω((N / log N) ^ (2 / 5)))` discrepancy for `bmpFunc r`**
[Sherstov2018Breaking]: for every `r ≥ 1`, there exists a hard
distribution `ν` under which the `(bmpInputLen r, 4)`-pattern communication problem of `bmpFunc r`
has discrepancy at most `1 / 2 ^ (r ^ 2 + 1)`. -/
theorem exists_discrepancy_le_bmpPattern {r : ℕ} (hr : 1 ≤ r) :
    ∃ ν : PMF ((Fin (bmpInputLen r) → Fin 4 → Bool) ×
        ((Fin (bmpInputLen r) → Fin 4) × (Fin (bmpInputLen r) → Bool))),
      Cslib.Communication.discrepancy ν
        (Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r)) ≤
        1 / (2 : ℝ) ^ (r ^ 2 + 1) := by
  obtain ⟨Φ, hΦ⟩ := exists_thresholdDual_bmpFunc hr
  obtain ⟨ν, hν⟩ := exists_discrepancy_patternFun_le_of_thresholdDual (k := 4) (by norm_num) hΦ
  have hsqrt : √(((4 : ℕ) : ℝ) ^ (r ^ 2 + 1)) = (2 : ℝ) ^ (r ^ 2 + 1) := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 _,
      pow_mul, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hν
  exact ⟨ν, hν⟩

/-- **Weakly unbounded-error (`PP^{cc}`) lower bound for `bmpFunc r`**
[Sherstov2018Breaking]: any public-coin randomized protocol of depth `c`
computing `patternFun (bmpInputLen r) 4 (bmpFunc r)` with error at most `1 / 2 - γ` satisfies
`2 * γ * 2 ^ (r ^ 2 + 1) ≤ 2 ^ c`. -/
theorem two_mul_pow_le_of_solves_bmpPattern {r c : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    {μ : Cslib.Communication.PublicCoin (Fin (bmpInputLen r) → Fin 4 → Bool)
      ((Fin (bmpInputLen r) → Fin 4) × (Fin (bmpInputLen r) → Bool)) Bool}
    (hμ : μ.Solves (1 / 2 - γ)
      (fun x y b => Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r) x y = b)
      Set.univ Set.univ)
    (hc : μ.depth ≤ c) :
    2 * γ * (2 : ℝ) ^ (r ^ 2 + 1) ≤ (2 : ℝ) ^ c := by
  obtain ⟨ν, hν⟩ := exists_discrepancy_le_bmpPattern hr
  have hdisc := hμ.two_mul_le_two_pow_mul_discrepancy hc ν
  have hbound : 2 * γ ≤ (2 : ℝ) ^ c * (1 / (2 : ℝ) ^ (r ^ 2 + 1)) :=
    hdisc.trans (mul_le_mul_of_nonneg_left hν (by positivity))
  rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (r ^ 2 + 1))] at hbound
  exact hbound

/-- **Public-coin bounded-error randomized communication complexity `Ω((N / log N) ^ (2 / 5))` for
`bmpFunc r`** [Sherstov2018Breaking] (surpassing
`PatternMatrix.patternFun_tribes_publicCoin_lower_bound`'s `Ω(N ^ (1 / 3))` bound). -/
theorem publicCoin_ecomplexity_bmpPattern_ge {r : ℕ} (hr : 1 ≤ r) :
    ((r ^ 2 - 1 : ℕ) : ℕ∞) ≤
      Cslib.Communication.PublicCoin.ecomplexityFun (1 / 3)
        (Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r)) := by
  rw [Cslib.Communication.PublicCoin.ecomplexityFun,
    Cslib.Communication.PublicCoin.le_ecomplexity_iff]
  intro μ hsol
  by_cases hfin : μ.depth = ⊤
  · simp [hfin]
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hc, Nat.cast_le]
    have hsol' : μ.Solves (1 / 2 - 1 / 6)
        (fun x y b => Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r) x y = b)
        Set.univ Set.univ := by
      simpa only [show (1 / 2 - 1 / 6 : ℝ) = 1 / 3 by norm_num] using hsol
    have hlb := two_mul_pow_le_of_solves_bmpPattern hr hsol' (by rw [hc])
    have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr
    have hpow : (2 : ℝ) ^ (r ^ 2 - 1) ≤ (2 : ℝ) ^ c := by
      have hsplit : (2 : ℝ) ^ (r ^ 2 + 1) = 4 * (2 : ℝ) ^ (r ^ 2 - 1) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
        congr 1; omega
      rw [hsplit] at hlb
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (r ^ 2 - 1) := by positivity
      linarith
    have hnat : 2 ^ (r ^ 2 - 1) ≤ 2 ^ c := by exact_mod_cast hpow
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hnat

/-- **Private-coin bounded-error randomized communication complexity `Ω((N / log N) ^ (2 / 5))`
for `bmpFunc r`** [Sherstov2018Breaking]. -/
theorem privateCoin_ecomplexity_bmpPattern_ge {r : ℕ} (hr : 1 ≤ r) :
    ((r ^ 2 - 1 : ℕ) : ℕ∞) ≤
      Cslib.Communication.PrivateCoin.ecomplexityFun (1 / 3)
        (Cslib.Communication.patternFun (bmpInputLen r) 4 (bmpFunc r)) :=
  (publicCoin_ecomplexity_bmpPattern_ge hr).trans
    (Cslib.Communication.PublicCoin.ecomplexity_le_privateCoin ..)

end Cslib.BitString

end
