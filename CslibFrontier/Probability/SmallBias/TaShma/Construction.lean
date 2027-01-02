/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.Contraction
public import CslibFrontier.Probability.SmallBias.TaShma.ExpanderWalkBias
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.Expander.LowerBound
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ta-Shma's `s`-wide replacement small-bias construction

This module assembles the locally invertible `s`-wide replacement contraction theorem
(`CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.Contraction`) with the
Justesen starter, modular torus alignment, `TrinomialField` inner Cayley graph, and expander-walk
small-bias spaces (`CslibFrontier.Probability.SmallBias.TaShma.{Starter,ExpanderWalkBias}`) to
establish the main small-bias theorems of [Ta-Shma, ECCC TR17-041][TaShma2017]:

1. **`s`-wide parity-walk sampling (`Cslib.BitString.sWideParityWalk`):**
   Outputs the parity sum `∑ r : Fin (t + 1), Z (sWidePath sys p.1 p.2 r)` along a `t`-step
   `s`-wide replacement walk. Its bias at any mask `S` equals the normalized inner product
   `⟪1, (sWideProdOp sys χ_S t * liftDiagSign _ χ_S) 1⟫ / |V₁ × (Fin s → D₁)|`
   (`bias_sWideParityWalk_eq_inner`, Theorem 18(2)-(3)) and satisfies both the sharper `s - 2`
   amplification bound (`isSmallBias_sWideParityWalk_sharp`, `2 ≤ s`) and the literal
   [Ta-Shma, Theorem 17, p. 17 and Theorem 18, p. 18][TaShma2017] bound
   `(λ₂ ^ s + s * λ₂ ^ (s - 1) + s ^ 2 * (λ₂ ^ (s - 3) + ζ)) ^ (t / s)` whenever
   `ε₀ + 2 * λ₁ ≤ λ₂ ^ 2` (`isSmallBias_sWideParityWalk`, `3 ≤ s`).
2. **Acyclic parameter schedule (`Cslib.BitString.TaShmaParams`):**
   Given `(k, s, u, cycles)`, sets `d_T = 2 * 3 ^ u`, inner degree `D₂ = 2 ^ (2 * d_T)`, starter
   precision `κ₀ = 2 * d_T + 3` (`ε₀ = 1 / (8 * D₂)` via `expanderWalkSmallBias`), modular torus
   alignment `q = 2 ^ (2 * d_T + 3)` (`β ≤ 1 / (8 * D₂)` via `modPadGridSample`), outer powered
   Gabber-Galil exponent `r = 17 * (2 * d_T + 3)` (`λ₁ ≤ 1 / (8 * D₂)`), outer label width
   `m = 3 * r`, and inner Cayley expander `H = trinomialInnerCayley u s m` (which has
   `HasCoordwiseSteps`, hence `ζ = 0`, and `1 / (2 * D₂) ≤ λ(H) ^ 2` by
   `Cslib.RotationMap.one_div_sqrt_two_mul_le_spectralExpansion`). Because
   `ε₀ + β + 2 * λ₁ ≤ 1 / (2 * D₂) ≤ λ(H) ^ 2`, there is zero circularity across parameters.
3. **Fixed-`α` near-optimal small-bias spaces (`Cslib.BitString.taShmaFixedAlpha`, Theorems 1, 20,
   and 21):**
   Choosing `s = max 4 (⌈6 / α⌉₊ + 3)` and `u = Nat.clog 3 (3 * s * (Nat.clog 2 s + 8))` yields an
   `ε`-biased sample space on `BitString k` (`isSmallBias_taShmaFixedAlpha`) of support size at
   most `taShmaFixedAlphaConst α * k / ε ^ (2 + α)` for every `k ≥ 1`, `0 < ε ≤ 1`, and `α > 0`
   (`taShmaFixedAlphaSize_le`, [Ta-Shma, Theorem 1, p. 8 and Theorems 20-21, p. 21][TaShma2017]).
4. **Optimal-`α` small-bias spaces (`Cslib.BitString.taShmaNearOptimal`, Theorem 2 and Lemma 22):**
   Selecting the dyadic width `s = 2 ^ (Nat.log 2 (L / max 1 (Nat.clog 2 L)) / 3)` for `L ≥ 1024`
   (and falling back to `expanderWalkSmallBias` for constant precision `L < 1024`) yields an
   `ε`-biased sample space on `BitString k` (`isSmallBias_taShmaNearOptimal_precision`) of support
   size at most `C * k * 2 ^ (2 * log₂(1 / ε) + C' * (log₂(1 / ε)) ^ (2/3) *
   (log₂(max 2 (log₂(1 / ε)))) ^ (1/3))` (`taShmaNearOptimalSize_precision_le`,
   [Ta-Shma, Theorem 2, p. 8 and Lemma 22, pp. 21-22][TaShma2017]).

The sample spaces `TaShmaParams.sample`, `taShmaFixedAlpha`, and `taShmaNearOptimal` are
`noncomputable` mathematical constructions built over `BinaryField` and `TrinomialField`. This
module certifies only their bias and support-size bounds; deterministic polynomial-time
constructibility (`ComputableInPolyTime`, [Ta-Shma, Definition 5 and Claim 23, pp. 9 and 22]
[TaShma2017]) is not certified here.

## Main definitions

* `Cslib.BitString.sWideParityWalk`: parity-XOR sample space along an `s`-wide replacement walk.
* `Cslib.BitString.TaShmaParams`, `Cslib.BitString.TaShmaParams.ofPrecision`,
  `Cslib.BitString.TaShmaParams.sWideSystem`, `Cslib.BitString.TaShmaParams.sample`: acyclic
  parameter schedule and instantiated `s`-wide replacement sample space (`noncomputable`).
* `Cslib.BitString.taShmaFixedAlphaSize`, `Cslib.BitString.taShmaFixedAlpha`,
  `Cslib.BitString.taShmaFixedAlphaConst`: fixed-`α` sample space for Ta-Shma Theorem 1
  (`noncomputable`).
* `Cslib.BitString.taShmaOptimalWidth`, `Cslib.BitString.taShmaNearOptimalSize`,
  `Cslib.BitString.taShmaNearOptimal`: optimal-`α` dyadic sample space for Ta-Shma Theorem 2
  (`noncomputable`).

## Main results

* `Cslib.BitString.bias_sWideParityWalk_eq_inner`,
  `Cslib.BitString.isSmallBias_sWideParityWalk_sharp`,
  `Cslib.BitString.isSmallBias_sWideParityWalk`: `s`-wide parity-walk algebraic identity and bias
  amplification [Ta-Shma, Theorems 17-18, pp. 17-18][TaShma2017].
* `Cslib.BitString.TaShmaParams.isSmallBias_sample`,
  `Cslib.BitString.TaShmaParams.isSmallBias_ofPrecision`,
  `Cslib.BitString.TaShmaParams.supportSize_ofPrecision_le`: concrete parameter-schedule bias and
  support-size bounds [Ta-Shma, Theorems 20-21, p. 21][TaShma2017].
* `Cslib.BitString.isSmallBias_taShmaFixedAlpha`, `Cslib.BitString.taShmaFixedAlphaSize_le`:
  fixed-`α` small-bias bound `O_α(k / ε ^ (2 + α))` [Ta-Shma, Theorem 1, p. 8][TaShma2017]
  (mathematical sample space only; polynomial-time constructibility is not certified here).
* `Cslib.BitString.isSmallBias_taShmaNearOptimal_precision`,
  `Cslib.BitString.taShmaNearOptimalSize_precision_le`: near-optimal small-bias bound
  `O(k * 2 ^ (2 log₂(1 / ε) + O((log₂(1 / ε)) ^ (2/3) * (log₂ log₂(1 / ε)) ^ (1/3))))`
  [Ta-Shma, Theorem 2, p. 8 and Lemma 22, pp. 21-22][TaShma2017] (mathematical sample space only;
  polynomial-time constructibility is not certified here).

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 1 (Theorems 1-2, p. 8), Section 4 (Theorems 17-18, pp. 17-19), and Section 5
  (Theorems 19-21 and Lemma 22, pp. 19-22).
* [A. Ben-Aroya, A. Ta-Shma, *A Combinatorial Construction of Almost-Ramanujan Graphs Using the
  Zig-Zag Product*][BenAroyaTaShma2011].
* Builds on `CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.Contraction`,
  `CslibFrontier.Probability.SmallBias.TaShma.ExpanderWalkBias`,
  `CslibFrontier.Foundations.Algebra.Group.AddChar`,
  `CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb`,
  `CslibFrontier.Foundations.Combinatorics.Expander.LowerBound`,
  `CslibFrontier.Foundations.Data.Finset.Expect`, `CslibFrontier.Tactic.LinarithCast`, and
  `CslibFrontier.Tactic.UniformRelabel` (Samuel Schlesinger), resting transitively on the
  `RotationMap` foundations (`Basic`, `Power`, `Loops`, `Walk`, `Tensor`: Bolton Bailey, Samuel
  Schlesinger; `GabberGalil`: Edward Lockhart, Samuel Schlesinger), `Trinomial` (Renfei Zhou), and
  `SmallBias.Code` (Christian Reitwiessner).
-/

public section

namespace Cslib.BitString

open Finset Probability Cslib.RotationMap
open scoped BigOperators RealInnerProductSpace Cslib.RotationMap Cslib.BitString

section SWideParityWalk

variable {V₁ D₁ D₂ ι : Type*} {s : ℕ}

/-- **`t`-step `s`-wide parity-walk sample space**
[Ta-Shma, Section 4, Theorem 17, p. 17][TaShma2017]: given a starting state
`p.1 : V₁ × (Fin s → D₁)` and inner step sequence `p.2 : Fin t → D₂`, outputs the coordinatewise
XOR sum of `Z` over all `t + 1` outer vertices visited by `sWidePath sys p.1 p.2`. -/
@[expose]
def sWideParityWalk (sys : SWideSystem V₁ D₁ D₂ s) (Z : V₁ → ι → Bool) (t : ℕ)
    (p : (V₁ × (Fin s → D₁)) × (Fin t → D₂)) : ι → Bool :=
  ∑ r : Fin (t + 1), Z (sWidePath sys p.1 p.2 r)

/-- A `0`-step `s`-wide parity walk outputs the base sample at the starting outer vertex. -/
@[simp, scoped grind =]
theorem sWideParityWalk_zero (sys : SWideSystem V₁ D₁ D₂ s) (Z : V₁ → ι → Bool)
    (v : V₁) (cloud : Fin s → D₁) (steps : Fin 0 → D₂) :
    sWideParityWalk sys Z 0 ((v, cloud), steps) = Z v := by
  rw [sWideParityWalk, Fin.sum_univ_one]
  rfl

/-- Appending one step `d` adds the base sample at the new outer vertex to the `s`-wide parity
walk. -/
@[simp, scoped grind =]
theorem sWideParityWalk_snoc (sys : SWideSystem V₁ D₁ D₂ s) (Z : V₁ → ι → Bool) (t : ℕ)
    (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) (d : D₂) :
    sWideParityWalk sys Z (t + 1) (p, Fin.snoc steps d) =
      sWideParityWalk sys Z t (p, steps) +
        Z (sWideTransition sys.outer sys.localInv sys.inner
          ⟨t % s, Nat.mod_lt t sys.width_pos⟩ (sWideWalkAt sys p steps t) d).1 := by
  simp only [sWideParityWalk, Fin.sum_univ_castSucc, sWidePath_snoc_castSucc, sWidePath_snoc_last]

/-- **Product-of-characters expectation identity for `sWideParityWalk`**
[Ta-Shma, Section 4, Theorem 18(2), p. 18][TaShma2017]. -/
theorem bias_sWideParityWalk_eq_expect [Fintype V₁] [Nonempty V₁] [Fintype D₁] [Nonempty D₁]
    [Fintype D₂] [Nonempty D₂] [Fintype ι] [DecidableEq ι]
    (sys : SWideSystem V₁ D₁ D₂ s) (Z : V₁ → ι → Bool) (t : ℕ) (S : Finset ι) :
    bias ((PMF.uniformOfFintype ((V₁ × (Fin s → D₁)) × (Fin t → D₂))).map
        (sWideParityWalk sys Z t)) S =
      𝔼 p : V₁ × (Fin s → D₁), 𝔼 steps : Fin t → D₂,
        ∏ r : Fin (t + 1), chi ℝ S (Z (sWidePath sys p steps r)) := by
  rw [bias_uniformOfFintype_map, Fintype.expect_prod_type]
  have hchi (p : V₁ × (Fin s → D₁)) (steps : Fin t → D₂) :
      chi ℝ S (sWideParityWalk sys Z t (p, steps)) =
        ∏ r : Fin (t + 1), chi ℝ S (Z (sWidePath sys p steps r)) :=
    Cslib.ForMathlib.AddChar.map_sum_eq_prod (chiChar ℝ S) univ
      (fun r : Fin (t + 1) => Z (sWidePath sys p steps r))
  simp_rw [hchi]

/-- **Exact algebraic parity-walk identity for `sWideParityWalk`**
[Ta-Shma, Section 4, Theorem 18(2)-(3), pp. 18-19][TaShma2017]. -/
theorem bias_sWideParityWalk_eq_inner [Fintype V₁] [Nonempty V₁] [Fintype D₁] [Nonempty D₁]
    [Fintype D₂] [Nonempty D₂] [Fintype ι] [DecidableEq ι]
    (sys : SWideSystem V₁ D₁ D₂ s) (Z : V₁ → ι → Bool) (t : ℕ) (S : Finset ι) :
    bias ((PMF.uniformOfFintype ((V₁ × (Fin s → D₁)) × (Fin t → D₂))).map
        (sWideParityWalk sys Z t)) S =
      ⟪WithLp.toLp 2 (fun _ : V₁ × (Fin s → D₁) => (1 : ℝ)),
        (sWideProdOp sys (fun v => chi ℝ S (Z v)) t *
          liftDiagSign (Fin s → D₁) (fun v => chi ℝ S (Z v)))
          (WithLp.toLp 2 fun _ => (1 : ℝ))⟫ /
        Fintype.card (V₁ × (Fin s → D₁)) := by
  rw [bias_sWideParityWalk_eq_expect]
  exact expect_prod_sign_sWidePath_eq_inner sys (fun v => chi ℝ S (Z v)) t

/-- **Cycle-power norm bound for `sWideParityWalk`**
[Ta-Shma, Section 4, Theorem 18(4), p. 18][TaShma2017]: at every mask `S`, the bias magnitude is
at most `‖sWideCycleOp sys (χ_S ∘ Z)‖ ^ (t / s)`. -/
theorem abs_bias_sWideParityWalk_le_opNorm_pow [Fintype V₁] [Nonempty V₁] [Fintype D₁]
    [Nonempty D₁] [Fintype D₂] [Nonempty D₂] [Fintype ι] [DecidableEq ι]
    (sys : SWideSystem V₁ D₁ D₂ s) (Z : V₁ → ι → Bool) (t : ℕ) (S : Finset ι) :
    |bias ((PMF.uniformOfFintype ((V₁ × (Fin s → D₁)) × (Fin t → D₂))).map
        (sWideParityWalk sys Z t)) S| ≤
      ‖sWideCycleOp sys (fun v => chi ℝ S (Z v))‖ ^ (t / s) := by
  rw [bias_sWideParityWalk_eq_expect]
  exact abs_expect_prod_sign_sWidePath_le_opNorm_pow sys (fun v => (abs_chi S (Z v)).le) t

/-- **`s`-wide replacement bias amplification (sharper `s - 2` form)**
[Ta-Shma, Section 4, Theorems 17-18, pp. 17-18][TaShma2017]: for `2 ≤ s`, a `ζ`-pseudorandom inner
graph, and an `ε₀`-biased base space `Z` satisfying `ε₀ + 2 * λ(G) ≤ λ(H) ^ 2`, `sWideParityWalk`
has bias at most `(λ₂ ^ s + s * λ₂ ^ (s - 1) + (s * (s - 1) / 2) * (λ₂ ^ (s - 2) + ζ)) ^ (t / s)`.
-/
theorem isSmallBias_sWideParityWalk_sharp [Fintype V₁] [Nonempty V₁] [Fintype D₁] [Nonempty D₁]
    [DecidableEq D₁] [Fintype D₂] [Nonempty D₂] [Fintype ι] [DecidableEq ι]
    (sys : SWideSystem V₁ D₁ D₂ s) (hs : 2 ≤ s) {Z : V₁ → ι → Bool} {ε₀ ζ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype V₁).map Z))
    (hpr : IsSubintervalPseudoRandom sys.inner sys.localInv ζ)
    (hbal : ε₀ + 2 * sys.outer.spectralExpansion ≤ sys.inner.spectralExpansion ^ 2) (t : ℕ) :
    IsSmallBias
      ((sys.inner.spectralExpansion ^ s +
          s * sys.inner.spectralExpansion ^ (s - 1) +
          (s : ℝ) * (s - 1) / 2 * (sys.inner.spectralExpansion ^ (s - 2) + ζ)) ^ (t / s))
      ((PMF.uniformOfFintype ((V₁ × (Fin s → D₁)) × (Fin t → D₂))).map
        (sWideParityWalk sys Z t)) := by
  intro S hS
  have hmean : |𝔼 v : V₁, chi ℝ S (Z v)| ≤ ε₀ := by
    simpa only [bias_uniformOfFintype_map] using hZ S hS
  have hcyc := opNorm_sWideCycle_le_sharp sys hs (fun v => (abs_chi S (Z v)).le) hpr
    (by linarith)
  exact (abs_bias_sWideParityWalk_le_opNorm_pow sys Z t S).trans
    (pow_le_pow_left₀ (norm_nonneg _) hcyc (t / s))

/-- **Literal Ta-Shma `s`-wide replacement bias amplification**
[Ta-Shma, Section 4, Theorem 17, p. 17 and Theorem 18, p. 18][TaShma2017]: for `3 ≤ s`, a
`ζ`-pseudorandom inner graph, and an `ε₀`-biased base space `Z` satisfying
`ε₀ + 2 * λ(G) ≤ λ(H) ^ 2`, `sWideParityWalk` has bias at most
`(λ₂ ^ s + s * λ₂ ^ (s - 1) + s ^ 2 * (λ₂ ^ (s - 3) + ζ)) ^ (t / s)`. -/
theorem isSmallBias_sWideParityWalk [Fintype V₁] [Nonempty V₁] [Fintype D₁] [Nonempty D₁]
    [DecidableEq D₁] [Fintype D₂] [Nonempty D₂] [Fintype ι] [DecidableEq ι]
    (sys : SWideSystem V₁ D₁ D₂ s) (hs : 3 ≤ s) {Z : V₁ → ι → Bool} {ε₀ ζ : ℝ}
    (hZ : IsSmallBias ε₀ ((PMF.uniformOfFintype V₁).map Z))
    (hpr : IsSubintervalPseudoRandom sys.inner sys.localInv ζ)
    (hbal : ε₀ + 2 * sys.outer.spectralExpansion ≤ sys.inner.spectralExpansion ^ 2) (t : ℕ) :
    IsSmallBias
      ((sys.inner.spectralExpansion ^ s +
          s * sys.inner.spectralExpansion ^ (s - 1) +
          (s : ℝ) ^ 2 * (sys.inner.spectralExpansion ^ (s - 3) + ζ)) ^ (t / s))
      ((PMF.uniformOfFintype ((V₁ × (Fin s → D₁)) × (Fin t → D₂))).map
        (sWideParityWalk sys Z t)) := by
  intro S hS
  have hmean : |𝔼 v : V₁, chi ℝ S (Z v)| ≤ ε₀ := by
    simpa only [bias_uniformOfFintype_map] using hZ S hS
  have hcyc := opNorm_sWideCycle_le sys hs (fun v => (abs_chi S (Z v)).le) hpr (by linarith)
  exact (abs_bias_sWideParityWalk_le_opNorm_pow sys Z t S).trans
    (pow_le_pow_left₀ (norm_nonneg _) hcyc (t / s))

end SWideParityWalk

section TaShmaSchedule

/-- Named-field acyclic parameter schedule for Ta-Shma's `s`-wide replacement small-bias
construction [Ta-Shma, Section 5, pp. 19-21][TaShma2017]. All derived degrees, powers, grid
dimensions, and support sizes are determined purely from `(bitLen, width, trinomialLevel, cycles)`
with zero circularity. -/
@[ext]
structure TaShmaParams where
  /-- Output bit-length `k`. -/
  bitLen : ℕ
  /-- `s`-wide replacement width `s`. -/
  width : ℕ
  /-- `TrinomialField` level `u`, giving extension degree `d_T = 2 * 3 ^ u`. -/
  trinomialLevel : ℕ
  /-- Number of full `s`-step cycles in the `s`-wide walk (`walkSteps = cycles * width`). -/
  cycles : ℕ
  deriving DecidableEq, Repr

namespace TaShmaParams

/-- `TrinomialField` extension degree `d_T = 2 * 3 ^ u`. -/
@[expose] def trinomialDeg (p : TaShmaParams) : ℕ := 2 * 3 ^ p.trinomialLevel

/-- Inner Cayley expander degree `D₂ = 2 ^ (2 * d_T)`. -/
@[expose] def innerDeg (p : TaShmaParams) : ℕ := 2 ^ (2 * p.trinomialDeg)

/-- Dyadic precision `κ₀ = 2 * d_T + 3` for the intermediate expander-walk starter, modular padding
factor, and outer Gabber-Galil expansion (`(1 / 2) ^ κ₀ = 1 / (8 * D₂)`). -/
@[expose] def starterPrecision (p : TaShmaParams) : ℕ := 2 * p.trinomialDeg + 3

/-- Modular repetition factor `q = 2 ^ κ₀ = 8 * D₂` for torus alignment. -/
@[expose] def padFactor (p : TaShmaParams) : ℕ := 2 ^ p.starterPrecision

/-- Outer Gabber-Galil power `r = 17 * (2 * d_T + 3)` ensuring `λ₁ ≤ (1 / 2) ^ (2 * d_T + 3)`. -/
@[expose] def outerPower (p : TaShmaParams) : ℕ := 17 * p.starterPrecision

/-- Outer edge-label bit width `m = 3 * r`, matching `8 ^ r = 2 ^ m`. -/
@[expose] def outerLabelBits (p : TaShmaParams) : ℕ := 3 * p.outerPower

/-- Square torus side `m₁ = ⌈√(q * |starter|)⌉` for aligning `expanderWalkSmallBias` onto
`ZMod m₁ × ZMod m₁`. -/
@[expose] def gridSide (p : TaShmaParams) : ℕ :=
  modPadGridSide p.padFactor (expanderWalkSmallBiasSize p.bitLen p.starterPrecision)

/-- Total number of `s`-wide walk steps `t = cycles * width`. -/
@[expose] def walkSteps (p : TaShmaParams) : ℕ := p.cycles * p.width

/-- Total support size `(m₁ ^ 2 * (2 ^ m) ^ s) * D₂ ^ t` of the `s`-wide parity walk. -/
@[expose] def supportSize (p : TaShmaParams) : ℕ :=
  (p.gridSide * p.gridSide * (2 ^ p.outerLabelBits) ^ p.width) * p.innerDeg ^ p.walkSteps

/-- `p.trinomialDeg` is always at least `2`. -/
theorem two_le_trinomialDeg (p : TaShmaParams) : 2 ≤ p.trinomialDeg := by
  have h : 1 ≤ 3 ^ p.trinomialLevel := Nat.one_le_pow _ _ (by decide)
  simp only [trinomialDeg]
  omega

/-- `p.innerDeg` is always positive. -/
theorem innerDeg_pos (p : TaShmaParams) : 0 < p.innerDeg :=
  Nat.two_pow_pos _

/-- `p.innerDeg` is always nonzero as a typeclass instance. -/
instance (p : TaShmaParams) : NeZero p.innerDeg :=
  ⟨p.innerDeg_pos.ne'⟩

/-- `p.padFactor` is always positive. -/
theorem padFactor_pos (p : TaShmaParams) : 0 < p.padFactor :=
  Nat.two_pow_pos _

/-- `p.gridSide` is always positive. -/
theorem gridSide_pos (p : TaShmaParams) : 0 < p.gridSide :=
  modPadGridSide_pos _ _

/-- `p.gridSide` is always nonzero as a typeclass instance. -/
instance (p : TaShmaParams) : NeZero p.gridSide :=
  ⟨p.gridSide_pos.ne'⟩

/-- `p.supportSize` is always positive. -/
theorem supportSize_pos (p : TaShmaParams) : 0 < p.supportSize := by
  have h1 : 0 < p.gridSide := p.gridSide_pos
  have h2 : 0 < p.innerDeg := p.innerDeg_pos
  simp only [supportSize]
  positivity

/-- `p.supportSize` is always nonzero as a typeclass instance. -/
instance (p : TaShmaParams) : NeZero p.supportSize :=
  ⟨p.supportSize_pos.ne'⟩

/-- Computable bijection relabelling edge labels of `(gabberGalil p.gridSide).pow p.outerPower` as
`BitString p.outerLabelBits`. -/
@[expose]
def outerLabelEquiv (p : TaShmaParams) :
    (Fin p.outerPower → Fin 4 × Bool) ≃ BitString p.outerLabelBits :=
  (gabberGalilPowLabelEquiv p.outerPower).trans (BitString.equivFin p.outerLabelBits).symm

/-- Outer expander `(gabberGalil p.gridSide).pow p.outerPower` with edge labels relabelled to
`BitString p.outerLabelBits`. -/
@[expose]
def outerGraph (p : TaShmaParams) :
    RotationMap (ZMod p.gridSide × ZMod p.gridSide) (BitString p.outerLabelBits) :=
  ((gabberGalil p.gridSide).pow p.outerPower).relabel p.outerLabelEquiv

/-- Local edge-label inversion of `p.outerGraph`, obtained by conjugating `powLocalInv` along
`p.outerLabelEquiv`. -/
@[expose]
def outerLocalInv (p : TaShmaParams) :
    BitString p.outerLabelBits → BitString p.outerLabelBits :=
  p.outerLabelEquiv ∘ powLocalInv (Prod.map id (!·)) ∘ p.outerLabelEquiv.symm

/-- `p.outerGraph` is locally invertible with respect to `p.outerLocalInv`. -/
theorem hasLocalInversion_outerGraph (p : TaShmaParams) :
    p.outerGraph.HasLocalInversion p.outerLocalInv :=
  (hasLocalInversion_gabberGalil_pow p.gridSide p.outerPower).relabel p.outerLabelEquiv

/-- Spectral expansion bound `λ(p.outerGraph) ≤ (1 / 2) ^ p.starterPrecision`. -/
theorem spectralExpansion_outerGraph_le (p : TaShmaParams) :
    p.outerGraph.spectralExpansion ≤ (1 / 2 : ℝ) ^ p.starterPrecision := by
  rw [outerGraph, spectralExpansion_relabel]
  exact (spectralExpansion_gabberGalil_pow_le p.gridSide p.outerPower).trans
    (twentyThree_div_twentyFour_pow_seventeen_mul_le p.starterPrecision)

/-- Inner `TrinomialField` AGHP Cayley expander on `Fin p.width → BitString p.outerLabelBits`. -/
noncomputable def innerGraph (p : TaShmaParams) :
    RotationMap (Fin p.width → BitString p.outerLabelBits) (Fin p.innerDeg) :=
  trinomialInnerCayley p.trinomialLevel p.width p.outerLabelBits

/-- Unfolding formula for `p.innerGraph`. -/
@[simp, scoped grind =]
theorem innerGraph_eq (p : TaShmaParams) :
    p.innerGraph = trinomialInnerCayley p.trinomialLevel p.width p.outerLabelBits := by
  rfl

/-- `p.innerGraph` has coordinatewise bijective steps, hence is `0`-pseudorandom on all
subintervals. -/
theorem hasCoordwiseSteps_innerGraph (p : TaShmaParams) : p.innerGraph.HasCoordwiseSteps :=
  (hasCoordwiseSteps_iff _).mpr
    (exists_coordPerm_trinomialInnerCayley p.trinomialLevel p.width p.outerLabelBits)

/-- Spectral expansion upper bound `λ(p.innerGraph) ≤ (p.width * p.outerLabelBits) / 2 ^ d_T`. -/
theorem spectralExpansion_innerGraph_le (p : TaShmaParams) :
    p.innerGraph.spectralExpansion ≤
      ((p.width * p.outerLabelBits : ℕ) : ℝ) / 2 ^ p.trinomialDeg := by
  rw [trinomialDeg]
  refine (spectralExpansion_trinomialInnerCayley_le p.trinomialLevel p.width p.outerLabelBits).trans
    ?_
  gcongr
  exact Nat.cast_le.mpr (Nat.sub_le _ 1)

/-- Trace lower bound `1 / (2 * p.innerDeg) ≤ λ(p.innerGraph) ^ 2` for every positive width
`0 < p.width`, via `Cslib.RotationMap.one_div_sqrt_two_mul_le_spectralExpansion`. -/
private theorem one_div_two_mul_innerDeg_le_spectralExpansion_sq (p : TaShmaParams)
    (hw : 0 < p.width) :
    1 / (2 * (p.innerDeg : ℝ)) ≤ p.innerGraph.spectralExpansion ^ 2 := by
  have hcardD : Fintype.card (Fin p.innerDeg) = 2 ^ (2 * p.trinomialDeg) := Fintype.card_fin _
  have hcardV : Fintype.card (Fin p.width → BitString p.outerLabelBits) =
      2 ^ (p.width * p.outerLabelBits) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
  have hexp : 2 * p.trinomialDeg + 1 ≤ p.width * p.outerLabelBits := by
    have h1 : 2 * p.trinomialDeg + 1 ≤ p.outerLabelBits := by
      simp only [outerLabelBits, outerPower, starterPrecision]
      omega
    exact h1.trans (Nat.le_mul_of_pos_left _ hw)
  have hDV : 2 * Fintype.card (Fin p.innerDeg) ≤
      Fintype.card (Fin p.width → BitString p.outerLabelBits) := by
    rw [hcardD, hcardV, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos hexp
  have hsqrt := one_div_sqrt_two_mul_le_spectralExpansion p.innerGraph hDV
  rw [Fintype.card_fin] at hsqrt
  have hsq := pow_le_pow_left₀ (by positivity) hsqrt 2
  rw [one_div_pow, Real.sq_sqrt (by positivity)] at hsq
  exact hsq

/-- The bundled `s`-wide replacement system for `p` (for `0 < p.width`). -/
noncomputable def sWideSystem (p : TaShmaParams) (hw : 0 < p.width) :
    SWideSystem (ZMod p.gridSide × ZMod p.gridSide) (BitString p.outerLabelBits)
      (Fin p.innerDeg) p.width where
  outer := p.outerGraph
  localInv := p.outerLocalInv
  hasLocalInversion := p.hasLocalInversion_outerGraph
  inner := p.innerGraph
  width_pos := hw

/-- Outer graph projection of `p.sWideSystem`. -/
@[simp, scoped grind =]
theorem sWideSystem_outer (p : TaShmaParams) (hw : 0 < p.width) :
    (p.sWideSystem hw).outer = p.outerGraph := by
  rfl

/-- Local inversion projection of `p.sWideSystem`. -/
@[simp, scoped grind =]
theorem sWideSystem_localInv (p : TaShmaParams) (hw : 0 < p.width) :
    (p.sWideSystem hw).localInv = p.outerLocalInv := by
  rfl

/-- Inner graph projection of `p.sWideSystem`. -/
@[simp, scoped grind =]
theorem sWideSystem_inner (p : TaShmaParams) (hw : 0 < p.width) :
    (p.sWideSystem hw).inner = p.innerGraph := by
  rfl

/-- Computable seed equivalence between `Fin p.supportSize` and the `s`-wide parity-walk seed space
`((ZMod m₁ × ZMod m₁) × (Fin s → BitString m)) × (Fin t → Fin D₂)`. -/
@[expose]
def seedEquiv (p : TaShmaParams) :
    Fin p.supportSize ≃
      ((ZMod p.gridSide × ZMod p.gridSide) × (Fin p.width → BitString p.outerLabelBits)) ×
        (Fin p.walkSteps → Fin p.innerDeg) :=
  finProdFinEquiv.symm.trans <|
    Equiv.prodCongr
      (finProdFinEquiv.symm.trans <|
        Equiv.prodCongr (zmodProdEquivFin p.gridSide).symm <|
          finFunctionFinEquiv.symm.trans
            (Equiv.arrowCongr (Equiv.refl (Fin p.width))
              (BitString.equivFin p.outerLabelBits).symm))
      finFunctionFinEquiv.symm

/-- Modularly aligned intermediate expander-walk base sample on `ZMod p.gridSide × ZMod p.gridSide`.
-/
noncomputable def baseSample (p : TaShmaParams) :
    ZMod p.gridSide × ZMod p.gridSide → BitString p.bitLen :=
  modPadGridSample p.padFactor (expanderWalkSmallBias p.bitLen p.starterPrecision)

/-- Unfolding formula for `p.baseSample`. -/
@[simp, scoped grind =]
theorem baseSample_eq (p : TaShmaParams) :
    p.baseSample = modPadGridSample p.padFactor
      (expanderWalkSmallBias p.bitLen p.starterPrecision) := by
  rfl

/-- The `noncomputable` Ta-Shma `s`-wide parity-walk sample space indexed by `Fin p.supportSize`
(mathematical sample space only; polynomial-time constructibility is not certified here). -/
noncomputable def sample (p : TaShmaParams) (hw : 0 < p.width) (idx : Fin p.supportSize) :
    BitString p.bitLen :=
  sWideParityWalk (p.sWideSystem hw) p.baseSample p.walkSteps (p.seedEquiv idx)

/-- Unfolding formula for `p.sample`. -/
@[simp, scoped grind =]
theorem sample_apply (p : TaShmaParams) (hw : 0 < p.width) (idx : Fin p.supportSize) :
    p.sample hw idx =
      sWideParityWalk (p.sWideSystem hw) p.baseSample p.walkSteps (p.seedEquiv idx) := by
  rfl

/-- Acyclic spectral balancing: `ε₀ + β + 2 * λ(p.outerGraph) ≤ λ(p.innerGraph) ^ 2` for every
`0 < p.width`. -/
theorem balance_le_inner_spectralExpansion_sq (p : TaShmaParams) (hw : 0 < p.width) :
    ((1 / 2 : ℝ) ^ p.starterPrecision + 1 / (p.padFactor : ℝ)) +
        2 * p.outerGraph.spectralExpansion ≤
      p.innerGraph.spectralExpansion ^ 2 := by
  have hpad : (1 : ℝ) / (p.padFactor : ℝ) = (1 / 2 : ℝ) ^ p.starterPrecision := by
    simp only [padFactor, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
  have hhalf : 4 * (1 / 2 : ℝ) ^ p.starterPrecision = 1 / (2 * (p.innerDeg : ℝ)) := by
    simp only [starterPrecision, innerDeg, pow_add, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
    ring
  have hlam : p.outerGraph.spectralExpansion ≤ (1 / 2 : ℝ) ^ p.starterPrecision :=
    p.spectralExpansion_outerGraph_le
  have hlow := p.one_div_two_mul_innerDeg_le_spectralExpansion_sq hw
  linarith

/-- **Cycle bias theorem for `TaShmaParams.sample`**: whenever `0 < p.width` and
`p.width ^ 2 * (p.width * p.outerLabelBits) ^ (p.width - 2) ≤ 2 ^ p.trinomialDeg`, each full
`p.width`-step cycle shrinks the bias by `(1 / 2) ^ ((p.width - 3) * p.trinomialDeg)` (for
`p.width ≤ 3`, the exponent vanishes and the bound reduces to `IsSmallBias 1`). -/
theorem isSmallBias_sample (p : TaShmaParams) (hw : 0 < p.width)
    (hdeg : p.width ^ 2 * (p.width * p.outerLabelBits) ^ (p.width - 2) ≤
      2 ^ p.trinomialDeg) :
    IsSmallBias ((1 / 2 : ℝ) ^ (p.cycles * (p.width - 3) * p.trinomialDeg))
      ((PMF.uniformOfFintype (Fin p.supportSize)).map (p.sample hw)) := by
  by_cases hw3 : p.width ≤ 3
  · rw [Nat.sub_eq_zero_of_le hw3, mul_zero, zero_mul, pow_zero]
    exact isSmallBias_one _
  · have hlaw :
        (PMF.uniformOfFintype (Fin p.supportSize)).map (p.sample hw) =
          (PMF.uniformOfFintype _).map
            (sWideParityWalk (p.sWideSystem hw) p.baseSample p.walkSteps) := by
      relabel_uniform p.seedEquiv
    rw [hlaw]
    have hbase : IsSmallBias ((1 / 2 : ℝ) ^ p.starterPrecision + 1 / (p.padFactor : ℝ))
        ((PMF.uniformOfFintype _).map p.baseSample) :=
      isSmallBias_modPadGridSample p.padFactor_pos
        (isSmallBias_expanderWalkSmallBias p.bitLen p.starterPrecision)
    have hpr : IsSubintervalPseudoRandom p.innerGraph p.outerLocalInv 0 :=
      p.hasCoordwiseSteps_innerGraph.isSubintervalPseudoRandom_zero p.outerLocalInv
    have hwalk := isSmallBias_sWideParityWalk_sharp (p.sWideSystem hw) (by omega) hbase
      hpr (p.balance_le_inner_spectralExpansion_sq hw) p.walkSteps
    refine hwalk.mono ?_
    have hdiv : p.walkSteps / p.width = p.cycles := Nat.mul_div_cancel p.cycles hw
    set l₂ := p.innerGraph.spectralExpansion
    have hl0 : 0 ≤ l₂ := p.innerGraph.spectralExpansion_nonneg
    have hl1 : l₂ ≤ 1 := p.innerGraph.spectralExpansion_le_one
    have hw1 : (1 : ℝ) ≤ p.width := by cast_linarith
    have hbase_nonneg :
        0 ≤ l₂ ^ p.width + p.width * l₂ ^ (p.width - 1) +
          (p.width : ℝ) * (p.width - 1) / 2 * l₂ ^ (p.width - 2) := by
      have hsub : 0 ≤ (p.width : ℝ) - 1 := sub_nonneg.mpr hw1
      positivity
    rw [hdiv, sWideSystem_inner, add_zero, mul_assoc p.cycles, mul_comm p.cycles, pow_mul]
    refine pow_le_pow_left₀ hbase_nonneg ?_ p.cycles
    have hcoef :
        (1 : ℝ) + p.width + (p.width : ℝ) * (p.width - 1) / 2 ≤ (p.width : ℝ) ^ 2 := by
      nlinarith [show (3 : ℝ) ≤ p.width by cast_linarith]
    have h1 : l₂ ^ p.width ≤ l₂ ^ (p.width - 2) := pow_le_pow_of_le_one hl0 hl1 (by omega)
    have h2 : l₂ ^ (p.width - 1) ≤ l₂ ^ (p.width - 2) :=
      pow_le_pow_of_le_one hl0 hl1 (by omega)
    have hsum : l₂ ^ p.width + p.width * l₂ ^ (p.width - 1) +
        (p.width : ℝ) * (p.width - 1) / 2 * l₂ ^ (p.width - 2) ≤
        (p.width : ℝ) ^ 2 * l₂ ^ (p.width - 2) := by
      nlinarith [pow_nonneg hl0 (p.width - 2), Nat.cast_nonneg (α := ℝ) p.width]
    have hsub : l₂ ^ (p.width - 2) ≤
        (((p.width * p.outerLabelBits : ℕ) : ℝ) / 2 ^ p.trinomialDeg) ^ (p.width - 2) :=
      pow_le_pow_left₀ hl0 p.spectralExpansion_innerGraph_le _
    have hdegR : (p.width : ℝ) ^ 2 * ((p.width * p.outerLabelBits : ℕ) : ℝ) ^ (p.width - 2) ≤
        (2 : ℝ) ^ p.trinomialDeg := by
      exact_mod_cast hdeg
    have hden : (0 : ℝ) < ((2 : ℝ) ^ p.trinomialDeg) ^ (p.width - 2) := by positivity
    have hrhs : (1 / 2 : ℝ) ^ ((p.width - 3) * p.trinomialDeg) *
        ((2 : ℝ) ^ p.trinomialDeg) ^ (p.width - 2) = (2 : ℝ) ^ p.trinomialDeg := by
      have hsplit : p.width - 2 = (p.width - 3) + 1 := by omega
      rw [one_div_pow, ← pow_mul, mul_comm p.trinomialDeg (p.width - 2), hsplit, add_mul, one_mul,
        pow_add, one_div, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    refine hsum.trans <| (mul_le_mul_of_nonneg_left hsub (sq_nonneg _)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hden, hrhs]
    exact hdegR

/-- `TrinomialField` level `u = Nat.clog 3 (3 * s * (Nat.clog 2 s + 8))` chosen for width `s`,
ensuring `6 * s * (Nat.clog 2 s + 8) ≤ 2 * 3 ^ u ≤ 18 * s * (Nat.clog 2 s + 8)`. -/
@[expose] def trinomialLevelFor (s : ℕ) : ℕ :=
  Nat.clog 3 (3 * s * (Nat.clog 2 s + 8))

/-- Acyclic parameter schedule for bit-length `k`, width `s`, and dyadic target precision `L`
(achieving bias `≤ (1 / 2) ^ L` for `4 ≤ s`). -/
@[expose] def ofPrecision (k s L : ℕ) : TaShmaParams where
  bitLen := k
  width := s
  trinomialLevel := trinomialLevelFor s
  cycles :=
    let g := (s - 3) * (2 * 3 ^ trinomialLevelFor s)
    (L + g - 1) / g

/-- Bit-length projection of `ofPrecision`. -/
@[simp]
theorem ofPrecision_bitLen (k s L : ℕ) : (ofPrecision k s L).bitLen = k := rfl

/-- Width projection of `ofPrecision`. -/
@[simp]
theorem ofPrecision_width (k s L : ℕ) : (ofPrecision k s L).width = s := rfl

/-- Positivity of `(ofPrecision k s L).width` from `0 < s`. -/
theorem ofPrecision_width_pos (k : ℕ) {s : ℕ} (hs : 0 < s) (L : ℕ) :
    0 < (ofPrecision k s L).width := hs

/-- Trinomial level projection of `ofPrecision`. -/
@[simp]
theorem ofPrecision_trinomialLevel (k s L : ℕ) :
    (ofPrecision k s L).trinomialLevel = trinomialLevelFor s := rfl

/-- Lower bound `6 * s * (Nat.clog 2 s + 8) ≤ (ofPrecision k s L).trinomialDeg`. -/
theorem six_mul_le_trinomialDeg_ofPrecision (k s L : ℕ) :
    6 * s * (Nat.clog 2 s + 8) ≤ (ofPrecision k s L).trinomialDeg := by
  have h : 3 * s * (Nat.clog 2 s + 8) ≤ 3 ^ trinomialLevelFor s :=
    Nat.le_pow_clog (by decide : 1 < 3) _
  simp only [trinomialDeg, ofPrecision_trinomialLevel]
  nlinarith

/-- Upper bound `(ofPrecision k s L).trinomialDeg ≤ 18 * s * (Nat.clog 2 s + 8)` for `1 ≤ s`. -/
theorem trinomialDeg_ofPrecision_le (k : ℕ) {s : ℕ} (hs : 1 ≤ s) (L : ℕ) :
    (ofPrecision k s L).trinomialDeg ≤ 18 * s * (Nat.clog 2 s + 8) := by
  have hgt : 1 < 3 * s * (Nat.clog 2 s + 8) := by nlinarith
  have hpos : 0 < trinomialLevelFor s := Nat.clog_pos (by decide : 1 < 3) hgt
  have hlt : 3 ^ (trinomialLevelFor s - 1) < 3 * s * (Nat.clog 2 s + 8) := by
    simpa only [trinomialLevelFor, Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self (b := 3) hgt
  have hpow : 3 ^ trinomialLevelFor s = 3 * 3 ^ (trinomialLevelFor s - 1) := by
    rw [← pow_succ']
    exact congrArg (3 ^ ·) (by omega)
  simp only [trinomialDeg, ofPrecision_trinomialLevel, hpow]
  nlinarith

/-- Linear-vs-exponential bound `36 * (n + 8) + 3 ≤ 512 * 2 ^ n` for all `n : ℕ`. -/
private theorem linear_le_mul_two_pow (n : ℕ) : 36 * (n + 8) + 3 ≤ 512 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Verification of the cycle contraction condition for `ofPrecision k s L` at every width `2 ≤ s`.
-/
private theorem cycleCondition_ofPrecision (k : ℕ) {s : ℕ} (hs : 2 ≤ s) (L : ℕ) :
    s ^ 2 * (s * (ofPrecision k s L).outerLabelBits) ^ (s - 2) ≤
      2 ^ (ofPrecision k s L).trinomialDeg := by
  set ℓ := Nat.clog 2 s
  set d := (ofPrecision k s L).trinomialDeg
  have hs_le : s ≤ 2 ^ ℓ := Nat.le_pow_clog one_lt_two s
  have hd_lo : 6 * s * (ℓ + 8) ≤ d := six_mul_le_trinomialDeg_ofPrecision k s L
  have hd_hi : d ≤ 18 * s * (ℓ + 8) := trinomialDeg_ofPrecision_le k (by omega) L
  have h2d3 : 2 * d + 3 ≤ 2 ^ (2 * ℓ + 9) := by
    have hlin := linear_le_mul_two_pow ℓ
    have h1 : 2 * d + 3 ≤ (36 * (ℓ + 8) + 3) * s := by nlinarith
    have h2 : (36 * (ℓ + 8) + 3) * s ≤ (2 ^ 9 * 2 ^ ℓ) * 2 ^ ℓ :=
      Nat.mul_le_mul (by simpa only [show (2 ^ 9 : ℕ) = 512 by decide] using hlin) hs_le
    calc 2 * d + 3 ≤ (2 ^ 9 * 2 ^ ℓ) * 2 ^ ℓ := h1.trans h2
      _ = 2 ^ (2 * ℓ + 9) := by
          rw [← pow_add, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
  have hsm : s * (ofPrecision k s L).outerLabelBits ≤ 2 ^ (3 * ℓ + 15) := by
    have hbits : (ofPrecision k s L).outerLabelBits = 51 * (2 * d + 3) := by
      simp only [outerLabelBits, outerPower, starterPrecision, d]
      ring
    rw [hbits]
    calc s * (51 * (2 * d + 3)) ≤ 2 ^ ℓ * (2 ^ 6 * 2 ^ (2 * ℓ + 9)) :=
          Nat.mul_le_mul hs_le (Nat.mul_le_mul (by decide) h2d3)
      _ = 2 ^ (3 * ℓ + 15) := by
          rw [← pow_add, ← pow_add]
          exact congrArg (2 ^ ·) (by omega)
  have hexp : 2 * ℓ + (s - 2) * (3 * ℓ + 15) ≤ d := by
    have hmul : (s - 2) * (3 * ℓ + 15) + 2 * (3 * ℓ + 15) = s * (3 * ℓ + 15) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hs]
    have h36 : s * (3 * ℓ + 15) ≤ 6 * s * (ℓ + 8) := by nlinarith
    omega
  calc s ^ 2 * (s * (ofPrecision k s L).outerLabelBits) ^ (s - 2)
      ≤ (2 ^ ℓ) ^ 2 * (2 ^ (3 * ℓ + 15)) ^ (s - 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hs_le 2) (Nat.pow_le_pow_left hsm _)
    _ = 2 ^ (2 * ℓ + (s - 2) * (3 * ℓ + 15)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm ℓ 2, mul_comm (3 * ℓ + 15)]
    _ ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hexp

/-- **Ta-Shma Theorem 20 (dyadic form)** [Ta-Shma, Section 5, Theorem 20, p. 21][TaShma2017]: for
every `k, L : ℕ` and width `4 ≤ s`, `(ofPrecision k s L).sample` is `((1 / 2) ^ L)`-biased. -/
theorem isSmallBias_ofPrecision (k : ℕ) {s : ℕ} (hs : 4 ≤ s) (L : ℕ) :
    IsSmallBias ((1 / 2 : ℝ) ^ L)
      ((PMF.uniformOfFintype (Fin (ofPrecision k s L).supportSize)).map
        ((ofPrecision k s L).sample (ofPrecision_width_pos k (by omega) L))) := by
  have hcyc_cond :
      (ofPrecision k s L).width ^ 2 *
          ((ofPrecision k s L).width * (ofPrecision k s L).outerLabelBits) ^
            ((ofPrecision k s L).width - 2) ≤
        2 ^ (ofPrecision k s L).trinomialDeg := by
    simpa only [ofPrecision_width] using cycleCondition_ofPrecision k (by omega) L
  refine ((ofPrecision k s L).isSmallBias_sample (ofPrecision_width_pos k (by omega) L)
    hcyc_cond).mono ?_
  set g := (s - 3) * (ofPrecision k s L).trinomialDeg
  have hg : 0 < g := Nat.mul_pos (by omega) (by linarith [(ofPrecision k s L).two_le_trinomialDeg])
  have hcyc : L ≤ (ofPrecision k s L).cycles * g := by
    have hmod := Nat.div_add_mod (L + g - 1) g
    have hlt := Nat.mod_lt (L + g - 1) hg
    change L ≤ ((L + g - 1) / g) * g
    rw [mul_comm]
    omega
  rw [ofPrecision_width, mul_assoc]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hcyc

/-- **Ta-Shma Theorem 20** [Ta-Shma, Section 5, Theorem 20, p. 21][TaShma2017]: for every `k : ℕ`,
width `4 ≤ s`, and real `0 < ε`, `(ofPrecision k s (expanderWalkPrecision ε)).sample` is
`ε`-biased. -/
theorem isSmallBias_ofPrecision_eps (k : ℕ) {s : ℕ} (hs : 4 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    IsSmallBias ε
      ((PMF.uniformOfFintype (Fin (ofPrecision k s (expanderWalkPrecision ε)).supportSize)).map
        ((ofPrecision k s (expanderWalkPrecision ε)).sample
          (ofPrecision_width_pos k (by omega) _))) :=
  (isSmallBias_ofPrecision k hs (expanderWalkPrecision ε)).mono
    (half_pow_expanderWalkPrecision_le hε)

/-- Pure `ℕ` upper bound on `p.supportSize` in terms of `p.bitLen` and the walk parameters. -/
theorem supportSize_le_mul_two_pow (p : TaShmaParams) (hk : 1 ≤ p.bitLen) :
    p.supportSize ≤
      p.bitLen *
        2 ^ (33 + p.starterPrecision * (expanderWalkExp + 1) +
            p.width * p.outerLabelBits + 2 * p.trinomialDeg * p.walkSteps) := by
  have hgrid : p.gridSide * p.gridSide ≤
      p.bitLen * 2 ^ (33 + p.starterPrecision * (expanderWalkExp + 1)) := by
    have h1 := modPadGridSide_sq_le_two_mul p.padFactor_pos
      (expanderWalkSmallBiasSize_pos p.bitLen p.starterPrecision)
    have h2 := expanderWalkSmallBiasSize_le hk p.starterPrecision
    have hpow : 2 * p.padFactor * (2 ^ 32 * p.bitLen * (2 ^ expanderWalkExp) ^ p.starterPrecision) =
        p.bitLen * 2 ^ (33 + p.starterPrecision * (expanderWalkExp + 1)) := by
      simp only [padFactor, ← pow_mul]
      rw [mul_comm expanderWalkExp p.starterPrecision,
        show 33 + p.starterPrecision * (expanderWalkExp + 1) =
          1 + p.starterPrecision + 32 + p.starterPrecision * expanderWalkExp by ring]
      simp only [pow_add, pow_one]
      ring
    exact (h1.trans (Nat.mul_le_mul_left _ h2)).trans_eq hpow
  have hcloud : (2 ^ p.outerLabelBits) ^ p.width = 2 ^ (p.width * p.outerLabelBits) := by
    rw [← pow_mul, mul_comm]
  have hsteps : p.innerDeg ^ p.walkSteps = 2 ^ (2 * p.trinomialDeg * p.walkSteps) := by
    simp only [innerDeg, ← pow_mul]
  rw [supportSize, hcloud, hsteps]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgrid)).trans_eq ?_
  simp only [pow_add]
  ring

/-- **Support-size bound for `TaShmaParams.ofPrecision`** (core of
[Ta-Shma, Section 5, Theorem 21, p. 21][TaShma2017]): for every `1 ≤ k`, `4 ≤ s`, and `L : ℕ`,
`(ofPrecision k s L).supportSize ≤ k * 2 ^ (2 ^ 24 * s ^ 2 * (Nat.clog 2 s + 8)) *
2 ^ ((2 + 6 / (s - 3)) * L)`. -/
theorem supportSize_ofPrecision_le {k s : ℕ} (hk : 1 ≤ k) (hs : 4 ≤ s) (L : ℕ) :
    ((ofPrecision k s L).supportSize : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ ((2 ^ 24 * s ^ 2 * (Nat.clog 2 s + 8) : ℕ) : ℝ) *
        (2 : ℝ) ^ ((2 + 6 / ((s : ℝ) - 3)) * L) := by
  set p := ofPrecision k s L
  set ℓ := Nat.clog 2 s
  set d := p.trinomialDeg
  have hd_hi : d ≤ 18 * s * (ℓ + 8) := trinomialDeg_ofPrecision_le k (by omega) L
  have hs3 : (0 : ℝ) < (s : ℝ) - 3 := by cast_linarith
  have hstep_real : (2 : ℝ) * d * p.walkSteps ≤
      (2 + 6 / ((s : ℝ) - 3)) * L + 2 * (s : ℝ) * d := by
    have hcycR : (p.cycles : ℝ) * (((s : ℝ) - 3) * d) ≤ L + ((s : ℝ) - 3) * d := by
      rw [← show ((s - 3 : ℕ) : ℝ) = (s : ℝ) - 3 by
        rw [Nat.cast_sub (by omega : 3 ≤ s), Nat.cast_ofNat]]
      exact_mod_cast (Nat.div_mul_le_self (L + (s - 3) * d - 1) ((s - 3) * d)).trans (by omega)
    have hwalk : (2 : ℝ) * d * p.walkSteps =
        (2 * (s : ℝ) / ((s : ℝ) - 3)) * ((p.cycles : ℝ) * (((s : ℝ) - 3) * d)) := by
      simp only [p, walkSteps, ofPrecision, Nat.cast_mul]
      field_simp [hs3.ne']
    rw [hwalk]
    refine (mul_le_mul_of_nonneg_left hcycR (by positivity)).trans_eq ?_
    field_simp [hs3.ne']
    ring
  have hov : 33 + p.starterPrecision * (expanderWalkExp + 1) + s * p.outerLabelBits + 2 * s * d ≤
      2 ^ 24 * s ^ 2 * (ℓ + 8) := by
    have hsB : s * (ℓ + 8) ≤ s ^ 2 * (ℓ + 8) := Nat.mul_le_mul_right _ (by nlinarith)
    have hsp : p.starterPrecision ≤ 37 * (s * (ℓ + 8)) := by
      have : 3 ≤ s * (ℓ + 8) := by nlinarith
      simp only [starterPrecision]
      linarith [hd_hi]
    have hbits : p.outerLabelBits = 51 * p.starterPrecision := (Nat.mul_assoc 3 17 _).symm
    have hexp : expanderWalkExp + 1 = 260101 := by rfl
    have ht1 : 33 ≤ 33 * (s ^ 2 * (ℓ + 8)) :=
      Nat.le_mul_of_pos_right 33 (Nat.mul_pos (pow_pos (by omega : 0 < s) 2) (Nat.succ_pos _))
    have ht2 : p.starterPrecision * 260101 ≤ 37 * 260101 * (s ^ 2 * (ℓ + 8)) :=
      (Nat.mul_le_mul_right 260101 (hsp.trans (Nat.mul_le_mul_left 37 hsB))).trans_eq (by ring)
    have ht3 : s * (51 * p.starterPrecision) ≤ 51 * 37 * (s ^ 2 * (ℓ + 8)) :=
      (Nat.mul_le_mul_left s (Nat.mul_le_mul_left 51 hsp)).trans_eq (by ring)
    have ht4 : 2 * s * d ≤ 36 * (s ^ 2 * (ℓ + 8)) :=
      (Nat.mul_le_mul_left (2 * s) hd_hi).trans_eq (by ring)
    have hsum : 33 + p.starterPrecision * 260101 + s * (51 * p.starterPrecision) + 2 * s * d ≤
        (33 + 37 * 260101 + 51 * 37 + 36) * (s ^ 2 * (ℓ + 8)) := by
      simpa only [← Nat.add_mul] using
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3) ht4
    rw [hbits, hexp, mul_assoc (2 ^ 24)]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  refine (by exact_mod_cast supportSize_le_mul_two_pow p hk : (p.supportSize : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ (33 + p.starterPrecision * (expanderWalkExp + 1) +
        s * p.outerLabelBits + 2 * d * p.walkSteps)).trans ?_
  rw [mul_assoc (k : ℝ), ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add two_pos]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (Nat.cast_nonneg _)
  have hovR : (33 : ℝ) + p.starterPrecision * (expanderWalkExp + 1) +
      s * p.outerLabelBits + 2 * (s : ℝ) * d ≤ ((2 ^ 24 * s ^ 2 * (ℓ + 8) : ℕ) : ℝ) := by
    exact_mod_cast hov
  have hlhs : ((33 + p.starterPrecision * (expanderWalkExp + 1) +
      s * p.outerLabelBits + 2 * d * p.walkSteps : ℕ) : ℝ) ≤
      ((33 : ℝ) + p.starterPrecision * (expanderWalkExp + 1) +
        s * p.outerLabelBits + 2 * (s : ℝ) * d) + (2 + 6 / ((s : ℝ) - 3)) * L := by
    cast_linarith [hstep_real]
  exact hlhs.trans (add_le_add hovR le_rfl)

end TaShmaParams

attribute [scoped grind =]
  TaShmaParams.ofPrecision_bitLen
  TaShmaParams.ofPrecision_width
  TaShmaParams.ofPrecision_trinomialLevel

scoped grind_pattern TaShmaParams.two_le_trinomialDeg => p.trinomialDeg
scoped grind_pattern TaShmaParams.innerDeg_pos => p.innerDeg
scoped grind_pattern TaShmaParams.padFactor_pos => p.padFactor
scoped grind_pattern TaShmaParams.gridSide_pos => p.gridSide
scoped grind_pattern TaShmaParams.supportSize_pos => p.supportSize

end TaShmaSchedule

section HeadlineTheoremOne

/-- Width `s = max 4 (⌈6 / α⌉₊ + 3)` chosen for fixed exponent slack `α > 0`, ensuring
`2 + 6 / (s - 3) ≤ 2 + α`. -/
noncomputable def taShmaFixedAlphaWidth (α : ℝ) : ℕ :=
  max 4 (⌈6 / α⌉₊ + 3)

/-- Unfolding formula for `taShmaFixedAlphaWidth`. -/
@[simp, scoped grind =]
theorem taShmaFixedAlphaWidth_eq (α : ℝ) :
    taShmaFixedAlphaWidth α = max 4 (⌈6 / α⌉₊ + 3) := by
  rfl

/-- `taShmaFixedAlphaWidth α` is always at least `4`. -/
theorem four_le_taShmaFixedAlphaWidth (α : ℝ) : 4 ≤ taShmaFixedAlphaWidth α :=
  le_max_left 4 _

scoped grind_pattern four_le_taShmaFixedAlphaWidth => taShmaFixedAlphaWidth α

/-- Support size of `taShmaFixedAlpha k ε α`. -/
noncomputable def taShmaFixedAlphaSize (k : ℕ) (ε α : ℝ) : ℕ :=
  (TaShmaParams.ofPrecision k (taShmaFixedAlphaWidth α) (expanderWalkPrecision ε)).supportSize

/-- Unfolding formula for `taShmaFixedAlphaSize`. -/
@[simp, scoped grind =]
theorem taShmaFixedAlphaSize_eq (k : ℕ) (ε α : ℝ) :
    taShmaFixedAlphaSize k ε α =
      (TaShmaParams.ofPrecision k (taShmaFixedAlphaWidth α)
        (expanderWalkPrecision ε)).supportSize := by
  rfl

/-- `taShmaFixedAlphaSize k ε α` is always positive. -/
theorem taShmaFixedAlphaSize_pos (k : ℕ) (ε α : ℝ) : 0 < taShmaFixedAlphaSize k ε α :=
  TaShmaParams.supportSize_pos _

scoped grind_pattern taShmaFixedAlphaSize_pos => taShmaFixedAlphaSize k ε α

/-- `taShmaFixedAlphaSize k ε α` is always nonzero as a typeclass instance. -/
instance (k : ℕ) (ε α : ℝ) : NeZero (taShmaFixedAlphaSize k ε α) :=
  ⟨(taShmaFixedAlphaSize_pos k ε α).ne'⟩

/-- **Fixed-`α` near-optimal small-bias sample space** (mathematical construction for
[Ta-Shma, Theorem 1, p. 8 and Theorems 20-21, p. 21][TaShma2017]): for every `k : ℕ`, `ε > 0`, and
`α > 0`, produces a `noncomputable` `ε`-biased sample space on `BitString k` of support size
`O_α(k / ε ^ (2 + α))`. Polynomial-time constructibility ([Ta-Shma, Definition 5 and Claim 23]
[TaShma2017]) is not certified here. -/
noncomputable def taShmaFixedAlpha (k : ℕ) (ε α : ℝ)
    (idx : Fin (taShmaFixedAlphaSize k ε α)) : BitString k :=
  (TaShmaParams.ofPrecision k (taShmaFixedAlphaWidth α) (expanderWalkPrecision ε)).sample
    (TaShmaParams.ofPrecision_width_pos k (by linarith [four_le_taShmaFixedAlphaWidth α]) _) idx

/-- Unfolding formula for `taShmaFixedAlpha`. -/
@[simp, scoped grind =]
theorem taShmaFixedAlpha_apply (k : ℕ) (ε α : ℝ) (idx : Fin (taShmaFixedAlphaSize k ε α)) :
    taShmaFixedAlpha k ε α idx =
      (TaShmaParams.ofPrecision k (taShmaFixedAlphaWidth α) (expanderWalkPrecision ε)).sample
        (TaShmaParams.ofPrecision_width_pos k (by linarith [four_le_taShmaFixedAlphaWidth α]) _)
        (idx.cast (taShmaFixedAlphaSize_eq k ε α)) := by
  rfl

/-- Explicit `α`-dependent constant `C(α)` in the `O_α(k / ε ^ (2 + α))` support-size bound of
`taShmaFixedAlpha`. -/
noncomputable def taShmaFixedAlphaConst (α : ℝ) : ℝ :=
  (2 : ℝ) ^ ((2 ^ 24 * taShmaFixedAlphaWidth α ^ 2 *
      (Nat.clog 2 (taShmaFixedAlphaWidth α) + 8) : ℕ) : ℝ) *
    (4 : ℝ) ^ (2 + α)

/-- Unfolding formula for `taShmaFixedAlphaConst`. -/
@[simp, scoped grind =]
theorem taShmaFixedAlphaConst_eq (α : ℝ) :
    taShmaFixedAlphaConst α =
      (2 : ℝ) ^ ((2 ^ 24 * taShmaFixedAlphaWidth α ^ 2 *
          (Nat.clog 2 (taShmaFixedAlphaWidth α) + 8) : ℕ) : ℝ) *
        (4 : ℝ) ^ (2 + α) := by
  rfl

/-- `taShmaFixedAlphaConst α` is strictly positive for every `α : ℝ`. -/
theorem taShmaFixedAlphaConst_pos (α : ℝ) : 0 < taShmaFixedAlphaConst α := by
  rw [taShmaFixedAlphaConst_eq]
  positivity

scoped grind_pattern taShmaFixedAlphaConst_pos => taShmaFixedAlphaConst α

/-- Dyadic precision upper bound: `2 ^ expanderWalkPrecision ε ≤ 4 / ε` for `0 < ε ≤ 1`. -/
private theorem two_pow_expanderWalkPrecision_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (2 : ℝ) ^ expanderWalkPrecision ε ≤ 4 / ε := by
  rcases Nat.eq_zero_or_pos (expanderWalkPrecision ε) with h0 | hpos
  · rw [h0, pow_zero, le_div_iff₀ hε]
    linarith
  · have hgt : 1 < ⌈ε⁻¹⌉₊ := by
      by_contra hle
      have h0' : expanderWalkPrecision ε = 0 := by
        rw [expanderWalkPrecision_eq]
        exact Nat.clog_of_right_le_one (by omega) 2
      omega
    have hlt : 2 ^ (expanderWalkPrecision ε - 1) < ⌈ε⁻¹⌉₊ := by
      simpa only [expanderWalkPrecision_eq, Nat.pred_eq_sub_one] using
        Nat.pow_pred_clog_lt_self (b := 2) hgt
    have hceil_lt : (⌈ε⁻¹⌉₊ : ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hε.le)
    have h1le : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hsplit : (2 : ℝ) ^ expanderWalkPrecision ε =
        2 * (2 : ℝ) ^ (expanderWalkPrecision ε - 1) := by
      rw [← pow_succ']
      exact congrArg ((2 : ℝ) ^ ·) (by omega)
    rw [hsplit, div_eq_mul_inv]
    cast_linarith [hlt, hceil_lt, h1le]

/-- **Ta-Shma Theorem 1 (bias bound)** [Ta-Shma, Theorem 1, p. 8 and Theorem 20, p. 21][TaShma2017]:
for every `k : ℕ`, `0 < ε`, and `α : ℝ`, `taShmaFixedAlpha k ε α` is `ε`-biased. -/
theorem isSmallBias_taShmaFixedAlpha (k : ℕ) {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    IsSmallBias ε
      ((PMF.uniformOfFintype (Fin (taShmaFixedAlphaSize k ε α))).map
        (taShmaFixedAlpha k ε α)) :=
  TaShmaParams.isSmallBias_ofPrecision_eps k (four_le_taShmaFixedAlphaWidth α) hε

/-- **Ta-Shma Theorem 1 & Theorem 21 (support-size bound)**
[Ta-Shma, Theorem 1, p. 8 and Theorem 21, p. 21][TaShma2017]: for every `k ≥ 1`, `0 < ε ≤ 1`, and
`α > 0`, the support size of `taShmaFixedAlpha k ε α` is at most
`taShmaFixedAlphaConst α * k / ε ^ (2 + α)` (polynomial-time constructibility is not certified
here). -/
theorem taShmaFixedAlphaSize_le {k : ℕ} (hk : 1 ≤ k) {ε α : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : 0 < α) :
    (taShmaFixedAlphaSize k ε α : ℝ) ≤
      taShmaFixedAlphaConst α * k / ε ^ (2 + α) := by
  set s := taShmaFixedAlphaWidth α
  set L := expanderWalkPrecision ε
  have hs : 4 ≤ s := four_le_taShmaFixedAlphaWidth α
  have hs3 : (0 : ℝ) < (s : ℝ) - 3 := by cast_linarith
  have hslack : 6 / ((s : ℝ) - 3) ≤ α := by
    have hceil : 6 / α ≤ (s : ℝ) - 3 := by
      have h1 : ⌈6 / α⌉₊ + 3 ≤ s := le_max_right 4 _
      have h2 : 6 / α ≤ (⌈6 / α⌉₊ : ℝ) := Nat.le_ceil _
      cast_linarith [h1, h2]
    rw [div_le_iff₀ hs3]
    have hmul := mul_le_mul_of_nonneg_left hceil hα.le
    rw [mul_div_cancel₀ _ hα.ne'] at hmul
    linarith
  have hL : (2 : ℝ) ^ ((2 + 6 / ((s : ℝ) - 3)) * L) ≤ (4 : ℝ) ^ (2 + α) / ε ^ (2 + α) := by
    have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ one_le_two
    have hpow : (2 : ℝ) ^ ((2 + 6 / ((s : ℝ) - 3)) * L) =
        ((2 : ℝ) ^ L) ^ (2 + 6 / ((s : ℝ) - 3)) := by
      rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    rw [hpow, ← Real.div_rpow (by positivity) hε.le]
    exact (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)).trans <|
      Real.rpow_le_rpow (by positivity) (two_pow_expanderWalkPrecision_le hε hε1) (by linarith)
  have hsup := TaShmaParams.supportSize_ofPrecision_le hk hs L
  calc (taShmaFixedAlphaSize k ε α : ℝ)
      ≤ (k : ℝ) * (2 : ℝ) ^ ((2 ^ 24 * s ^ 2 * (Nat.clog 2 s + 8) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((2 + 6 / ((s : ℝ) - 3)) * L) := hsup
    _ ≤ (k : ℝ) * (2 : ℝ) ^ ((2 ^ 24 * s ^ 2 * (Nat.clog 2 s + 8) : ℕ) : ℝ) *
          ((4 : ℝ) ^ (2 + α) / ε ^ (2 + α)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = taShmaFixedAlphaConst α * k / ε ^ (2 + α) := by
        rw [taShmaFixedAlphaConst_eq]
        ring

end HeadlineTheoremOne

section HeadlineTheoremTwo

/-- Computable dyadic optimal width `s(L) = max 4 (2 ^ (Nat.log 2 (L / max 1 (Nat.clog 2 L)) / 3))`
for [Ta-Shma, Lemma 22, p. 22][TaShma2017]. -/
@[expose] def taShmaOptimalWidth (L : ℕ) : ℕ :=
  max 4 (2 ^ (Nat.log 2 (L / max 1 (Nat.clog 2 L)) / 3))

/-- `taShmaOptimalWidth L` is always at least `4`. -/
theorem four_le_taShmaOptimalWidth (L : ℕ) : 4 ≤ taShmaOptimalWidth L :=
  le_max_left 4 _

scoped grind_pattern four_le_taShmaOptimalWidth => taShmaOptimalWidth L

/-- Support size of `taShmaNearOptimal k L`: uses `expanderWalkSmallBias` in the constant-precision
regime `L < 1024` and `TaShmaParams.ofPrecision` at width `taShmaOptimalWidth L` for `1024 ≤ L`. -/
@[expose] def taShmaNearOptimalSize (k L : ℕ) : ℕ :=
  if L < 1024 then
    expanderWalkSmallBiasSize k L
  else
    (TaShmaParams.ofPrecision k (taShmaOptimalWidth L) L).supportSize

/-- `taShmaNearOptimalSize k L` is always positive. -/
theorem taShmaNearOptimalSize_pos (k L : ℕ) : 0 < taShmaNearOptimalSize k L := by
  simp only [taShmaNearOptimalSize]
  split_ifs
  · exact expanderWalkSmallBiasSize_pos k L
  · exact TaShmaParams.supportSize_pos _

scoped grind_pattern taShmaNearOptimalSize_pos => taShmaNearOptimalSize k L

/-- `taShmaNearOptimalSize k L` is always nonzero as a typeclass instance. -/
instance (k L : ℕ) : NeZero (taShmaNearOptimalSize k L) :=
  ⟨(taShmaNearOptimalSize_pos k L).ne'⟩

/-- **Near-optimal `((1 / 2) ^ L)`-biased sample space** (mathematical construction for
[Ta-Shma, Theorem 2, p. 8 and Lemma 22, pp. 21-22][TaShma2017]): uses `expanderWalkSmallBias` for
`L < 1024` and the `s`-wide replacement walk at dyadic width `taShmaOptimalWidth L` for
`1024 ≤ L`. This is a `noncomputable` construction; polynomial-time constructibility
([Ta-Shma, Definition 5 and Claim 23][TaShma2017]) is not certified here. -/
noncomputable def taShmaNearOptimal (k L : ℕ)
    (idx : Fin (taShmaNearOptimalSize k L)) : BitString k :=
  if h : L < 1024 then
    expanderWalkSmallBias k L (idx.cast (by simp only [taShmaNearOptimalSize, h, ↓reduceIte]))
  else
    (TaShmaParams.ofPrecision k (taShmaOptimalWidth L) L).sample
      (TaShmaParams.ofPrecision_width_pos k (by linarith [four_le_taShmaOptimalWidth L]) L)
      (idx.cast (by simp only [taShmaNearOptimalSize, h, ↓reduceIte]))

/-- Unfolding `taShmaNearOptimal` in the constant-precision regime `L < 1024`. -/
theorem taShmaNearOptimal_of_lt {k L : ℕ} (h : L < 1024)
    (idx : Fin (taShmaNearOptimalSize k L)) :
    taShmaNearOptimal k L idx =
      expanderWalkSmallBias k L
        (idx.cast (by simp only [taShmaNearOptimalSize, h, ↓reduceIte])) := by
  simp only [taShmaNearOptimal, h, ↓reduceDIte]

/-- Unfolding `taShmaNearOptimal` in the asymptotic regime `1024 ≤ L`. -/
theorem taShmaNearOptimal_of_le {k L : ℕ} (h : 1024 ≤ L)
    (idx : Fin (taShmaNearOptimalSize k L)) :
    taShmaNearOptimal k L idx =
      (TaShmaParams.ofPrecision k (taShmaOptimalWidth L) L).sample
        (TaShmaParams.ofPrecision_width_pos k (by linarith [four_le_taShmaOptimalWidth L]) L)
        (idx.cast (by simp only [taShmaNearOptimalSize, Nat.not_lt.mpr h, ↓reduceIte])) := by
  simp only [taShmaNearOptimal, Nat.not_lt.mpr h, ↓reduceDIte]
  rfl

/-- **`taShmaNearOptimal k L` is `((1 / 2) ^ L)`-biased** for all `k, L : ℕ`. -/
theorem isSmallBias_taShmaNearOptimal (k L : ℕ) :
    IsSmallBias ((1 / 2 : ℝ) ^ L)
      ((PMF.uniformOfFintype (Fin (taShmaNearOptimalSize k L))).map
        (taShmaNearOptimal k L)) := by
  by_cases h : L < 1024
  · have hsz : taShmaNearOptimalSize k L = expanderWalkSmallBiasSize k L := by
      simp only [taShmaNearOptimalSize, h, ↓reduceIte]
    have hlaw :
        (PMF.uniformOfFintype (Fin (taShmaNearOptimalSize k L))).map (taShmaNearOptimal k L) =
          (PMF.uniformOfFintype (Fin (expanderWalkSmallBiasSize k L))).map
            (expanderWalkSmallBias k L) :=
      Cslib.Tactic.UniformRelabel.uniformOfFintype_map_bijective (finCongr hsz).bijective
        fun idx => taShmaNearOptimal_of_lt h idx
    rw [hlaw]
    exact isSmallBias_expanderWalkSmallBias k L
  · have hle : 1024 ≤ L := Nat.le_of_not_lt h
    have hsz : taShmaNearOptimalSize k L =
        (TaShmaParams.ofPrecision k (taShmaOptimalWidth L) L).supportSize := by
      simp only [taShmaNearOptimalSize, h, ↓reduceIte]
    have hlaw :
        (PMF.uniformOfFintype (Fin (taShmaNearOptimalSize k L))).map (taShmaNearOptimal k L) =
          (PMF.uniformOfFintype
              (Fin (TaShmaParams.ofPrecision k (taShmaOptimalWidth L) L).supportSize)).map
            ((TaShmaParams.ofPrecision k (taShmaOptimalWidth L) L).sample
              (TaShmaParams.ofPrecision_width_pos k
                (by linarith [four_le_taShmaOptimalWidth L]) L)) :=
      Cslib.Tactic.UniformRelabel.uniformOfFintype_map_bijective (finCongr hsz).bijective
        fun idx => taShmaNearOptimal_of_le hle idx
    rw [hlaw]
    exact TaShmaParams.isSmallBias_ofPrecision k (four_le_taShmaOptimalWidth L) L

/-- **Ta-Shma Theorem 2 (bias bound)** [Ta-Shma, Theorem 2, p. 8][TaShma2017]: for every `k : ℕ`
and real `0 < ε`, `taShmaNearOptimal k (expanderWalkPrecision ε)` is `ε`-biased. -/
theorem isSmallBias_taShmaNearOptimal_precision (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsSmallBias ε
      ((PMF.uniformOfFintype (Fin (taShmaNearOptimalSize k (expanderWalkPrecision ε)))).map
        (taShmaNearOptimal k (expanderWalkPrecision ε))) :=
  (isSmallBias_taShmaNearOptimal k (expanderWalkPrecision ε)).mono
    (half_pow_expanderWalkPrecision_le hε)

/-- Explicit leading constant exponent `32 + 1024 * expanderWalkExp` in Theorem 2. -/
@[expose] def taShmaNearOptimalConstExp : ℕ := 32 + 1024 * expanderWalkExp

/-- Explicit subpolynomial overhead constant `2 * (96 + 2 ^ 25)` in Theorem 2. -/
@[expose] def taShmaNearOptimalOverheadConst : ℕ := 2 * (96 + 2 ^ 25)

/-- Elementary `ℕ` threshold inequality: `64 * (n + 11) ≤ 2 ^ (n + 10)` for all `n : ℕ`. -/
private theorem sixtyFour_mul_le_two_pow (n : ℕ) : 64 * (n + 11) ≤ 2 ^ (n + 10) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 10 = (n + 10) + 1 by omega, pow_succ]
    omega

/-- For `1024 ≤ L`, `64 * Nat.clog 2 L ≤ L` and `10 ≤ Nat.clog 2 L`. -/
private theorem sixtyFour_mul_clog_le {L : ℕ} (hL : 1024 ≤ L) :
    10 ≤ Nat.clog 2 L ∧ 64 * Nat.clog 2 L ≤ L := by
  have h10 : 10 ≤ Nat.clog 2 L := by
    simpa only [show (1024 : ℕ) = 2 ^ 10 by decide, Nat.clog_pow _ _ one_lt_two] using
      Nat.clog_mono_right 2 hL
  refine ⟨h10, ?_⟩
  rcases eq_or_lt_of_le h10 with hEq | hGt
  · rw [← hEq]
    omega
  · have hlt : 2 ^ (Nat.clog 2 L - 1) < L := by
      simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < L)
    have h64 := sixtyFour_mul_le_two_pow (Nat.clog 2 L - 11)
    rw [show Nat.clog 2 L - 11 + 11 = Nat.clog 2 L by omega,
      show Nat.clog 2 L - 11 + 10 = Nat.clog 2 L - 1 by omega] at h64
    omega

/-- Cube identity for the `(2/3, 1/3)` real-power product `(x ^ (2/3) * y ^ (1/3)) ^ 3 = x ^ 2 * y`.
-/
private theorem rpow_two_thirds_mul_one_third_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ ((2 : ℝ) / 3) * y ^ ((1 : ℝ) / 3)) ^ 3 = x ^ 2 * y := by
  rw [mul_pow, ← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy]
  norm_num

/-- **Ta-Shma Lemma 22 (dyadic exponent optimization)**
[Ta-Shma, Section 5, Lemma 22, pp. 21-22][TaShma2017]: for `1024 ≤ L`, the `s`-wide replacement
overhead at width `s = taShmaOptimalWidth L` is at most
`(96 + 2 ^ 25) * L ^ (2 / 3) * (Nat.clog 2 L) ^ (1 / 3)`. -/
theorem taShmaOptimalWidth_exponent_le {L : ℕ} (hL : 1024 ≤ L) :
    ((2 ^ 24 * taShmaOptimalWidth L ^ 2 * (Nat.clog 2 (taShmaOptimalWidth L) + 8) : ℕ) : ℝ) +
        6 / ((taShmaOptimalWidth L : ℝ) - 3) * L ≤
      (96 + 2 ^ 25 : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3) * ((Nat.clog 2 L : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  set w := Nat.clog 2 L
  have ⟨hw10, h64w⟩ := sixtyFour_mul_clog_le hL
  set Q := L / w
  have hQ64 : 64 ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hlogQ : 6 ≤ Nat.log 2 Q := (Nat.le_of_eq (Nat.log_pow one_lt_two 6).symm).trans
    (Nat.log_mono_right (b := 2) hQ64)
  set e := Nat.log 2 Q / 3
  set s := 2 ^ e
  have hs4 : 4 ≤ s := (Nat.le_of_eq (by decide : 4 = 2 ^ 2)).trans
    (Nat.pow_le_pow_right two_pos ((Nat.le_div_iff_mul_le (by decide)).mpr hlogQ))
  have hs_eq : taShmaOptimalWidth L = s := by
    have hmw : max 1 (Nat.clog 2 L) = w := max_eq_right (by omega)
    simp only [taShmaOptimalWidth, hmw]
    exact max_eq_right hs4
  have hs_cube_le : s ^ 3 ≤ Q := by
    rw [show s ^ 3 = 2 ^ (3 * e) by rw [← pow_mul, mul_comm]]
    exact (Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ 3)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hL_le64 : L ≤ 64 * s ^ 3 * w := by
    have hQ_lt : Q < 8 * s ^ 3 := (Nat.lt_pow_succ_log_self one_lt_two Q).trans_le <| by
      rw [show 8 * s ^ 3 = 2 ^ (3 * e + 3) by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_add, mul_comm e 3, add_comm]]
      exact Nat.pow_le_pow_right two_pos (Nat.lt_mul_div_succ (Nat.log 2 Q) (by decide : 0 < 3))
    have h1 : Q * w + L % w = L := by simpa only [Q, mul_comm] using Nat.div_add_mod L w
    nlinarith [Nat.mod_lt L (by omega : 0 < w), Nat.one_le_pow 3 s (by omega : 0 < s)]
  have hs3w_le : s ^ 3 * w ≤ L :=
    (Nat.mul_le_mul_right w hs_cube_le).trans (Nat.div_mul_le_self L w)
  have he_le_w : e ≤ w := (Nat.pow_le_pow_iff_right one_lt_two).mp <|
    (Nat.le_pow (by decide : 0 < 3)).trans <|
      hs_cube_le.trans <| (Nat.div_le_self L w).trans (Nat.le_pow_clog one_lt_two L)
  set R : ℝ := (L : ℝ) ^ ((2 : ℝ) / 3) * (w : ℝ) ^ ((1 : ℝ) / 3)
  have hRcube : R ^ 3 = (L : ℝ) ^ 2 * (w : ℝ) :=
    rpow_two_thirds_mul_one_third_cube (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htermA : (L : ℝ) / (s : ℝ) ≤ 4 * R := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp ?_
    rw [div_pow, mul_pow, hRcube, div_le_iff₀ (by positivity : (0 : ℝ) < (s : ℝ) ^ 3)]
    cast_nlinarith [hL_le64, sq_nonneg (L : ℝ)]
  have htermB : (s : ℝ) ^ 2 * (w : ℝ) ≤ R := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp ?_
    rw [hRcube, mul_pow, ← pow_mul,
      show (s : ℝ) ^ (2 * 3) * (w : ℝ) ^ 3 = ((s : ℝ) ^ 3 * (w : ℝ)) ^ 2 * (w : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs3w_le) 2) (Nat.cast_nonneg _)
  have hfrac : 6 / ((s : ℝ) - 3) * (L : ℝ) ≤ 96 * R := by
    have hle : 6 / ((s : ℝ) - 3) ≤ 24 / (s : ℝ) :=
      (div_le_div_iff₀ (by cast_linarith) (by positivity)).mpr (by cast_linarith)
    linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg L),
      show 24 / (s : ℝ) * (L : ℝ) = 24 * ((L : ℝ) / (s : ℝ)) by ring]
  have hovB : ((2 ^ 24 * s ^ 2 * (e + 8) : ℕ) : ℝ) ≤ (2 ^ 25 : ℝ) * R := by
    have he8 : (e : ℝ) + 8 ≤ 2 * (w : ℝ) := by cast_linarith
    have hstep : (s : ℝ) ^ 2 * ((e : ℝ) + 8) ≤ 2 * R := by
      nlinarith [mul_le_mul_of_nonneg_left he8 (sq_nonneg (s : ℝ))]
    push_cast
    rw [mul_assoc (16777216 : ℝ)]
    linarith
  rw [hs_eq, Nat.clog_pow 2 e one_lt_two]
  refine (add_le_add hovB hfrac).trans_eq ?_
  dsimp only [R]
  ring

/-- **Dyadic support-size bound for `taShmaNearOptimal k L`** (for `1024 ≤ L`, giving direct
input to both Theorem 2 and polynomial-time explicitness bounds). -/
theorem taShmaNearOptimalSize_le_of_le {k L : ℕ} (hk : 1 ≤ k) (hL : 1024 ≤ L) :
    (taShmaNearOptimalSize k L : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^ (2 * (L : ℝ) +
        (96 + 2 ^ 25 : ℝ) * (L : ℝ) ^ ((2 : ℝ) / 3) *
          ((Nat.clog 2 L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hsz : taShmaNearOptimalSize k L =
      (TaShmaParams.ofPrecision k (taShmaOptimalWidth L) L).supportSize := by
    simp only [taShmaNearOptimalSize, Nat.not_lt.mpr hL, ↓reduceIte]
  rw [hsz]
  refine (TaShmaParams.supportSize_ofPrecision_le hk (four_le_taShmaOptimalWidth L) L).trans ?_
  rw [mul_assoc (k : ℝ), ← Real.rpow_add two_pos]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    (Nat.cast_nonneg _)
  have hov := taShmaOptimalWidth_exponent_le hL
  linarith

/-- Comparison between dyadic precision `L = expanderWalkPrecision ε` and `x = log₂(1 / ε)`:
`L ≤ x + 2` for every `0 < ε ≤ 1`. -/
private theorem expanderWalkPrecision_le_logb_add_two {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (expanderWalkPrecision ε : ℝ) ≤ Real.logb 2 (1 / ε) + 2 := by
  have h2pow := two_pow_expanderWalkPrecision_le hε hε1
  have h1 : (2 : ℝ) ^ expanderWalkPrecision ε ≤ (2 : ℝ) ^ (Real.logb 2 (1 / ε) + 2) := by
    rw [Real.rpow_add two_pos, Real.rpow_logb two_pos one_lt_two.ne' (one_div_pos.mpr hε),
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    linarith [show 4 / ε = 1 / ε * 4 by ring]
  rw [← Real.rpow_natCast] at h1
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1

/-- Asymptotic comparison of `L ^ (2/3) * (clog 2 L) ^ (1/3)` with
`x ^ (2/3) * (log₂ (max 2 x)) ^ (1/3)` for `L = expanderWalkPrecision ε ≥ 1024`. -/
private theorem precision_rpow_le_logb {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hLge : 1024 ≤ expanderWalkPrecision ε) :
    (expanderWalkPrecision ε : ℝ) ^ ((2 : ℝ) / 3) *
        ((Nat.clog 2 (expanderWalkPrecision ε) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
      2 * (Real.logb 2 (1 / ε)) ^ ((2 : ℝ) / 3) *
        (Real.logb 2 (max 2 (Real.logb 2 (1 / ε)))) ^ ((1 : ℝ) / 3) := by
  set L := expanderWalkPrecision ε
  set x := Real.logb 2 (1 / ε)
  have hx0 : 0 ≤ x := Real.logb_nonneg one_lt_two ((one_le_div hε).mpr hε1)
  have hL_le : (L : ℝ) ≤ x + 2 := expanderWalkPrecision_le_logb_add_two hε hε1
  have hx_ge : (1022 : ℝ) ≤ x := by cast_linarith [hLge, hL_le]
  have hw_le : ((Nat.clog 2 L : ℕ) : ℝ) ≤ 2 * Real.logb 2 (max 2 x) := by
    have hwpos : 1 ≤ Nat.clog 2 L := (by decide : 1 ≤ 10).trans (sixtyFour_mul_clog_le hLge).1
    have hlt : (2 : ℝ) ^ (Nat.clog 2 L - 1) < (L : ℝ) := by
      exact_mod_cast (by simpa only [Nat.pred_eq_sub_one] using
        Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < L))
    have hlogL : ((Nat.clog 2 L - 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * x) := by
      rw [← Real.logb_two_pow]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    have hlog2x : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
      rw [Real.logb_mul two_ne_zero (by linarith), Real.logb_self_eq_one one_lt_two]
    have hlogx2 : (2 : ℝ) ≤ Real.logb 2 x := by
      simpa only [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_two_pow,
        Nat.cast_ofNat] using
        Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith : (4 : ℝ) ≤ x)
    rw [Nat.cast_sub hwpos, Nat.cast_one] at hlogL
    rw [max_eq_right (by linarith : (2 : ℝ) ≤ x)]
    linarith
  have hlogmax : 0 ≤ Real.logb 2 (max 2 x) :=
    Real.logb_nonneg one_lt_two (one_le_two.trans (le_max_left 2 x))
  refine (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith : (L : ℝ) ≤ 2 * x)
      (by norm_num))
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hw_le (by norm_num))
    (by positivity) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow two_pos.le hx0, Real.mul_rpow two_pos.le hlogmax,
    show (2 : ℝ) ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) *
      ((2 : ℝ) ^ ((1 : ℝ) / 3) * (Real.logb 2 (max 2 x)) ^ ((1 : ℝ) / 3)) =
      ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)) *
        x ^ ((2 : ℝ) / 3) * (Real.logb 2 (max 2 x)) ^ ((1 : ℝ) / 3) by ring,
    ← Real.rpow_add two_pos]
  norm_num

/-- **Ta-Shma Theorem 2 & Lemma 22 (support-size bound)**
[Ta-Shma, Theorem 2, p. 8 and Lemma 22, pp. 21-22][TaShma2017]: for every `k ≥ 1` and `0 < ε ≤ 1`,
the support size of `taShmaNearOptimal k (expanderWalkPrecision ε)` is at most
`2 ^ taShmaNearOptimalConstExp * k * 2 ^ (2 * log₂(1 / ε) + taShmaNearOptimalOverheadConst *
(log₂(1 / ε)) ^ (2 / 3) * (log₂(max 2 (log₂(1 / ε)))) ^ (1 / 3))` (polynomial-time constructibility
is not certified here). -/
theorem taShmaNearOptimalSize_precision_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (taShmaNearOptimalSize k (expanderWalkPrecision ε) : ℝ) ≤
      (2 : ℝ) ^ taShmaNearOptimalConstExp * k *
        (2 : ℝ) ^ (2 * Real.logb 2 (1 / ε) +
          (taShmaNearOptimalOverheadConst : ℝ) *
            (Real.logb 2 (1 / ε)) ^ ((2 : ℝ) / 3) *
            (Real.logb 2 (max 2 (Real.logb 2 (1 / ε)))) ^ ((1 : ℝ) / 3)) := by
  set L := expanderWalkPrecision ε
  set x := Real.logb 2 (1 / ε)
  have hx0 : 0 ≤ x := Real.logb_nonneg one_lt_two ((one_le_div hε).mpr hε1)
  have hlogmax : 1 ≤ Real.logb 2 (max 2 x) := by
    simpa only [Real.logb_self_eq_one one_lt_two] using
      Real.logb_le_logb_of_le one_lt_two two_pos (le_max_left 2 x)
  by_cases hL : L < 1024
  · rw [show taShmaNearOptimalSize k L = expanderWalkSmallBiasSize k L by
      simp only [taShmaNearOptimalSize, hL, ↓reduceIte]]
    have hstepR : (expanderWalkSmallBiasSize k L : ℝ) ≤
        (2 : ℝ) ^ (32 + L * expanderWalkExp) * k := by
      have hnatR : (expanderWalkSmallBiasSize k L : ℝ) ≤
          (2 : ℝ) ^ 32 * k * ((2 : ℝ) ^ expanderWalkExp) ^ L := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).mpr (expanderWalkSmallBiasSize_le hk L)
      refine hnatR.trans_eq ?_
      rw [← pow_mul, mul_comm expanderWalkExp L, pow_add]
      ring
    have hexp_le : 32 + L * expanderWalkExp ≤ taShmaNearOptimalConstExp :=
      Nat.add_le_add_left (Nat.mul_le_mul_right expanderWalkExp (by omega)) 32
    have hnatR : (expanderWalkSmallBiasSize k L : ℝ) ≤
        (2 : ℝ) ^ taShmaNearOptimalConstExp * k :=
      hstepR.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hexp_le)
        (Nat.cast_nonneg _))
    exact hnatR.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow one_le_two (by positivity)))
  · have hLge : 1024 ≤ L := Nat.le_of_not_lt hL
    have hconst4 : (4 : ℝ) ≤ (taShmaNearOptimalConstExp : ℝ) := by
      exact_mod_cast (by decide : 4 ≤ 32).trans (Nat.le_add_right 32 _)
    refine (taShmaNearOptimalSize_le_of_le hk hLge).trans ?_
    rw [mul_comm ((2 : ℝ) ^ taShmaNearOptimalConstExp), mul_assoc (k : ℝ),
      ← Real.rpow_natCast (2 : ℝ) taShmaNearOptimalConstExp, ← Real.rpow_add two_pos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      (Nat.cast_nonneg _)
    have hovC : (taShmaNearOptimalOverheadConst : ℝ) = 2 * (96 + 2 ^ 25 : ℝ) := by
      dsimp only [taShmaNearOptimalOverheadConst]
      push_cast
      ring
    rw [hovC]
    nlinarith [precision_rpow_le_logb hε hε1 hLge, expanderWalkPrecision_le_logb_add_two hε hε1]

end HeadlineTheoremTwo

section Witnesses

/-- Concrete `decide` boundary checks on `taShmaOptimalWidth`, `TaShmaParams.trinomialLevelFor`,
and `TaShmaParams.ofPrecision`. -/
private example :
    taShmaOptimalWidth 0 = 4 ∧
    taShmaOptimalWidth 1024 = 4 ∧
    TaShmaParams.trinomialLevelFor 4 = 5 ∧
    (TaShmaParams.ofPrecision 1 4 0).walkSteps = 0 := by
  decide

/-- Non-vacuity witness exercising `isSmallBias_taShmaFixedAlpha`, `taShmaFixedAlphaSize_le`,
`isSmallBias_taShmaNearOptimal_precision`, and `taShmaNearOptimalSize_precision_le` at
`k = 1`, `ε = 1 / 2`, `α = 1`. -/
private example :
    IsSmallBias (1 / 2 : ℝ)
      ((PMF.uniformOfFintype (Fin (taShmaFixedAlphaSize 1 (1 / 2) 1))).map
        (taShmaFixedAlpha 1 (1 / 2) 1)) ∧
    (taShmaFixedAlphaSize 1 (1 / 2) 1 : ℝ) ≤
      taShmaFixedAlphaConst 1 * 1 / (1 / 2 : ℝ) ^ (2 + (1 : ℝ)) ∧
    IsSmallBias (1 / 2 : ℝ)
      ((PMF.uniformOfFintype (Fin (taShmaNearOptimalSize 1 (expanderWalkPrecision (1 / 2))))).map
        (taShmaNearOptimal 1 (expanderWalkPrecision (1 / 2)))) ∧
    (taShmaNearOptimalSize 1 (expanderWalkPrecision (1 / 2)) : ℝ) ≤
      (2 : ℝ) ^ taShmaNearOptimalConstExp * 1 *
        (2 : ℝ) ^ (2 * Real.logb 2 (1 / (1 / 2 : ℝ)) +
          (taShmaNearOptimalOverheadConst : ℝ) *
            (Real.logb 2 (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / 3) *
            (Real.logb 2 (max 2 (Real.logb 2 (1 / (1 / 2 : ℝ))))) ^ ((1 : ℝ) / 3)) :=
  ⟨isSmallBias_taShmaFixedAlpha 1 (ε := 1 / 2) (by norm_num) 1,
    by simpa only [Nat.cast_one] using
      taShmaFixedAlphaSize_le le_rfl (ε := 1 / 2) (α := 1) (by norm_num) (by norm_num) one_pos,
    isSmallBias_taShmaNearOptimal_precision 1 (ε := 1 / 2) (by norm_num),
    by simpa only [Nat.cast_one] using
      taShmaNearOptimalSize_precision_le le_rfl (ε := 1 / 2) (by norm_num) (by norm_num)⟩

end Witnesses

end Cslib.BitString
