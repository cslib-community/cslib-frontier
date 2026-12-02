/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kernel-checked phase sectors, crossover bands and phase margins

For a SISO entry `L = H i j` of the transfer function of a rational model
`G : Cslib.LinearAlgebra.RatLTI n m p`, read as a loop gain, this module checks phase and crossover
specifications on frequency bands with the Sturm sign checks of
`CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.IntervalSign`. Every check is a Boolean
function that the kernel evaluates by `decide +kernel`. Nothing here needs `A` to be Hurwitz:
poles on the imaginary axis, such as the double pole at `s = 0` of a type II loop, are allowed
wherever the band avoids them.

## Phase sectors

With `H (s) = num (s) / χ (s)` (`RatLTI.transferFunction_apply_eq`), write
`num (i ω) conj (χ (i ω)) = R (ω²) + i ω I (ω²)` with rational polynomials `R` and `I`
(`Cslib.LinearAlgebra.mulConjParts`, `RatLTI.phaseParts`). Where `χ (i ω) ≠ 0`,
`H (i ω) = (R (ω²) + i ω I (ω²)) / Q (ω²)` with `Q (ω²) = |χ (i ω)|² > 0`
(`RatLTI.transferFunction_eq_phaseParts`). For `w = -H (i ω)` and a rational `t`, the conditions
`0 ≤ Im w` and `t Re w ≤ Im w` that define `Cslib.LinearAlgebra.phaseSector t` become
`P₁ (ω) = -ω I (ω²) ≥ 0` and `P₂ (ω) = t R (ω²) - ω I (ω²) ≥ 0` (`RatLTI.sectorPolys`), signs of
polynomials in `ω`, not `ω²`, since the phase is odd in `ω`. `RatLTI.phaseSectorOn` checks them
with `Cslib.RealRoot.nonnegOn` for `ω ≥ 0` on a band, and that `Q` has no root there.

For `0 ≤ t`, a nonzero `w` lies in `phaseSector t` exactly when `arctan t ≤ arg w`
(`Cslib.LinearAlgebra.arctan_le_arg_iff`), with Mathlib's principal argument in `(-π, π]`. So the
sector is `{r e^{iθ} : r > 0, arctan t ≤ θ ≤ π}` with `0` added, and at a gain crossover
(`‖L‖ = 1`) membership of `-L` is the textbook phase margin `PM ≥ arctan t`, measured as
`arg (-L) = 180° + ∠L` without choosing a branch of `∠L`. For `45°` take `t = 1`
(`Real.arctan_one`); another angle `φ₀` needs a rational `t ≥ tan φ₀`.

## Crossover bands and phase margins

`RatLTI.crossoverIn G i j ω₁ ω₂ γ₁² γ₂²` checks `‖H‖² ≥ γ₁²` on `(0, ω₁]` and `‖H‖² ≤ γ₂²` on
`[ω₂, ∞)`. The lower band starts at `0`: the check strips the factor `uᵏ` of `Q` at `u = ω² = 0`
before testing it for roots, so a loop with poles at the origin is accepted where `N - γ₁² Q`
stays nonnegative. Because `Cslib.RealRoot.nonnegOn` also gives strict positivity inside the
interval (`Cslib.RealRoot.eval_pos_of_nonnegOn`), every `ω > 0` with
`γ₂² ≤ ‖H (i ω)‖² ≤ γ₁²` lies in `[ω₁, ω₂]` (`RatLTI.mem_Icc_of_crossoverIn`), also for
`γ₁ = γ₂ = 1`.

For a loop gain `K L₀` with an uncertain real gain `K ∈ [k₋, k₊]`, `k₋ > 0`, a crossover of `K L₀`
is a frequency where `‖L₀‖² = 1 / K² ∈ [1 / k₊², 1 / k₋²]`, while `arg (-K L₀) = arg (-L₀)` does
not depend on `K`. `RatLTI.phaseMarginGe` checks `crossoverIn` with these thresholds and
`phaseSectorOn` on `[ω₁, ω₂]`; `RatLTI.phaseMargin_of_phaseMarginGe` states that every crossover
of `K L₀`, for every `K` in the interval, lies in `[ω₁, ω₂]` and has `arctan t ≤ arg (-K L₀)`.

A phase margin is not a stability proof: without an encirclement count (Nyquist), margins alone
do not show that the closed loop is stable, so a specification that needs stability states it
separately.

## Refutations

`RatLTI.phaseSectorVerdict` returns a `Cslib.LinearAlgebra.GainVerdict`: `proved`, or
`violated ω` for a rational `ω ≥ 0` in the band, found by the untrusted search
`Cslib.LinearAlgebra.witnessCandidates`, at which `P₁ < 0` or `P₂ < 0`, or `inconclusive`.
`RatLTI.phaseMarginRefuted G i j a b t` refutes a margin: on `[a, b]`, `0 < a`, the rational
squared gains at `a` and `b` (`RatLTI.sqGainAt`) lie on both sides of `1`, `Q` has no root, and
`P₁ < 0` or `P₂ < 0` throughout. By the intermediate value theorem the loop then has a crossover
in `[a, b]` with `arg (-L) < arctan t` (`RatLTI.exists_crossover_of_phaseMarginRefuted`).

## Main definitions

* `Cslib.LinearAlgebra.phaseSector`.
* `RatLTI.phaseParts`, `RatLTI.sectorPolys`, `RatLTI.phaseSectorOn`, `RatLTI.phaseSectorVerdict`.
* `RatLTI.crossoverIn`, `RatLTI.phaseMarginGe`, `RatLTI.phaseMarginRefuted`.

## Main results

* `Cslib.LinearAlgebra.arctan_le_arg_iff`: the sector as an argument bound.
* `RatLTI.neg_mem_phaseSector_of_phaseSectorOn`, `RatLTI.phaseSectorVerdict_holds`.
* `RatLTI.mem_Icc_of_crossoverIn`: the crossover band.
* `RatLTI.phaseMargin_of_phaseMarginGe`: the phase margin at every crossover, for every gain in an
  interval.
* `RatLTI.exists_crossover_of_phaseMarginRefuted`: a crossover with a smaller margin.
-/

public section

open Matrix Polynomial Complex Set Cslib.RealRoot

namespace Cslib.LinearAlgebra

/-! ### The sector -/

/-- The closed **phase sector** `{w | 0 ≤ Im w, t Re w ≤ Im w}`. For `0 ≤ t`, its nonzero points
are those with `arctan t ≤ arg w` (`arctan_le_arg_iff`). -/
@[expose] def phaseSector (t : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ t * w.re ≤ w.im}

/-- **The sector as an argument bound.** For `0 ≤ t` and `w ≠ 0`, `arctan t ≤ arg w` exactly when
`0 ≤ Im w` and `t Re w ≤ Im w`. -/
theorem arctan_le_arg_iff {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ≠ 0) :
    Real.arctan t ≤ arg w ↔ w ∈ phaseSector t := by
  have hπ := Real.arctan_lt_pi_div_two t
  have hπ' : -(Real.pi / 2) < Real.arctan t := Real.neg_pi_div_two_lt_arctan t
  constructor
  · intro h
    have him : 0 ≤ w.im := arg_nonneg_iff.1 ((Real.arctan_nonneg.2 ht).trans h)
    refine ⟨him, ?_⟩
    rcases le_or_gt w.re 0 with hre | hre
    · nlinarith
    · have habs := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
      have hmem : arg w ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.1 habs
      have := (Real.strictMonoOn_tan.le_iff_le ⟨hπ', hπ⟩ hmem).2 h
      rw [Real.tan_arctan, tan_arg, le_div_iff₀ hre] at this
      linarith
  · rintro ⟨him, hsec⟩
    by_contra hlt
    rw [not_le] at hlt
    have harg0 : 0 ≤ arg w := arg_nonneg_iff.2 him
    have hre : 0 < w.re := (abs_arg_lt_pi_div_two_iff.1
      (by rw [abs_of_nonneg harg0]; linarith)).resolve_right hw
    have := (Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨hπ', hπ⟩).2 hlt
    rw [Real.tan_arctan, tan_arg, div_lt_iff₀ hre] at this
    linarith

/-- The sector is a cone: it is closed under multiplication by a positive real. -/
private theorem ofReal_mul_mem_phaseSector {t K : ℝ} (hK : 0 < K) {w : ℂ}
    (hw : w ∈ phaseSector t) : (K : ℂ) * w ∈ phaseSector t := by
  obtain ⟨h1, h2⟩ := hw
  simp only [phaseSector, mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul]
  exact ⟨mul_nonneg hK.le h1, by nlinarith⟩

/-! ### Polynomials of the phase -/

/-- The value at `ω` of `P (ω²)`, from the coefficient list `spreadSq P`. -/
private theorem aeval_spreadSq (P : List ℚ) (ω : ℝ) :
    aeval ω (ofCoeffList (spreadSq P)) = aeval (ω ^ 2) (ofCoeffList P) := by
  induction P with
  | nil => simp [spreadSq]
  | cons a l ih =>
    simp only [spreadSq, ofCoeffList_cons, map_add, map_mul, aeval_C, aeval_X, ih, map_zero,
      zero_add]
    ring

namespace RatLTI

variable {n m p : ℕ} (G : RatLTI n m p)

/-- The coefficient lists `(R, I)`, in `u = ω²`, with
`num (i ω) conj (χ (i ω)) = R (ω²) + i ω I (ω²)` for the numerator `num` of the entry `(i, j)`,
so that `H (i ω) i j = (R (ω²) + i ω I (ω²)) / Q (ω²)` where `χ (i ω) ≠ 0`. -/
@[expose] def phaseParts (i j : ℕ) : List ℚ × List ℚ :=
  mulConjParts (G.numCoeffs i j) G.charCoeffs

/-- The **sector polynomials** in `ω` for the slope `t`: `P₁ (ω) = -ω I (ω²)` and
`P₂ (ω) = t R (ω²) - ω I (ω²)`. Where `χ (i ω) ≠ 0`, `-H (i ω) i j ∈ phaseSector t` exactly when
both are nonnegative at `ω`. -/
@[expose] def sectorPolys (i j : ℕ) (t : ℚ) : List ℚ × List ℚ :=
  let RI := G.phaseParts i j
  let ωI := CoeffList.shift 1 (spreadSq RI.2)
  (CoeffList.neg ωI, CoeffList.sub (CoeffList.smul t (spreadSq RI.1)) ωI)

/-- **The transfer function on the imaginary axis from the phase polynomials.** Where
`χ (i ω) ≠ 0`, `H (i ω) i j = (R (ω²) + i ω I (ω²)) / Q (ω²)`. -/
theorem transferFunction_eq_phaseParts (hc : G.resolventOk = true) (i : Fin p) (j : Fin m)
    {ω : ℝ} (hs : aeval ((ω : ℂ) * I) (ofCoeffList G.charCoeffs) ≠ 0) :
    G.toSystem.transferFunction ((ω : ℂ) * I) i j =
      (((aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1) : ℝ) : ℂ) +
        (ω : ℂ) * I * ((aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2) : ℝ) : ℂ)) /
          ((aeval (ω ^ 2) (ofCoeffList G.gainDen) : ℝ) : ℂ) := by
  rw [G.transferFunction_apply_eq hc hs, gainDen, ← normSq_aeval, phaseParts, ← aeval_mul_conj,
    ← mul_conj, mul_div_mul_right _ _ ((_root_.map_ne_zero _).2 hs)]

/-- The values of the sector polynomials. -/
private theorem aeval_sectorPolys (i j : ℕ) (t : ℚ) (ω : ℝ) :
    aeval ω (ofCoeffList (G.sectorPolys i j t).1) =
        -(ω * aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2)) ∧
      aeval ω (ofCoeffList (G.sectorPolys i j t).2) =
        t * aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1) -
          ω * aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2) := by
  simp only [sectorPolys, CoeffList.ofCoeffList_neg, CoeffList.ofCoeffList_sub,
    CoeffList.ofCoeffList_smul, CoeffList.ofCoeffList_shift, map_neg, map_sub, map_mul, aeval_X,
    aeval_C, pow_one, aeval_spreadSq, eq_ratCast, and_self]

/-- **The sector condition as two signs.** Where `Q (ω²) ≠ 0`, `-H (i ω) i j ∈ phaseSector t`
exactly when `P₁ (ω) ≥ 0` and `P₂ (ω) ≥ 0`. -/
private theorem neg_mem_phaseSector_iff (hc : G.resolventOk = true) (i : Fin p) (j : Fin m)
    (t : ℚ) {ω : ℝ} (hQ : aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0) :
    -G.toSystem.transferFunction ((ω : ℂ) * I) i j ∈ phaseSector t ↔
      0 ≤ aeval ω (ofCoeffList (G.sectorPolys i j t).1) ∧
        0 ≤ aeval ω (ofCoeffList (G.sectorPolys i j t).2) := by
  have hs : aeval ((ω : ℂ) * I) (ofCoeffList G.charCoeffs) ≠ 0 := fun h0 => hQ (by
    rw [gainDen, ← normSq_aeval, h0, map_zero])
  have hq : 0 < aeval (ω ^ 2) (ofCoeffList G.gainDen) :=
    lt_of_le_of_ne (by rw [gainDen, ← normSq_aeval]; exact normSq_nonneg _) hQ.symm
  obtain ⟨h1, h2⟩ := G.aeval_sectorPolys i j t ω
  rw [G.transferFunction_eq_phaseParts hc i j hs, h1, h2]
  set r := aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1)
  set x := aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2)
  set q := aeval (ω ^ 2) (ofCoeffList G.gainDen)
  have hre : (-((((r : ℂ) + (ω : ℂ) * I * (x : ℂ)) / (q : ℂ)))).re = -(r / q) := by
    simp [div_ofReal_re]
  have him : (-((((r : ℂ) + (ω : ℂ) * I * (x : ℂ)) / (q : ℂ)))).im = -(ω * x) / q := by
    simp [div_ofReal_im]
    ring
  simp only [phaseSector, mem_ofPred_eq, hre, him]
  rw [le_div_iff₀ hq, zero_mul, show (t : ℝ) * -(r / q) = -(t * r) / q by ring,
    div_le_div_iff_of_pos_right hq]
  constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by linarith⟩

/-! ### The phase-sector check -/

/-- **Phase-sector check.** On the band `B`, for `ω ≥ 0`: the resolvent check, `0 ≤ B.lo`, no root
of `Q`, and `P₁ ≥ 0`, `P₂ ≥ 0` (`sectorPolys`) on `[B.lo, B.hi]`. -/
@[expose] def phaseSectorOn (i : Fin p) (j : Fin m) (B : FreqBand) (t : ℚ) : Bool :=
  G.resolventOk && decide (0 ≤ B.lo) && rootFreeOn G.gainDen (B.lo * B.lo) B.sqHi &&
    nonnegOn (G.sectorPolys i j t).1 B.lo B.hi && nonnegOn (G.sectorPolys i j t).2 B.lo B.hi

/-- The band of `ω ≥ 0` in a `FreqBand`, as the set that `nonnegOn` sees. -/
private theorem mem_bandSet {B : FreqBand} {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    ω ∈ bandSet B.lo B.hi := by
  obtain ⟨h1, h2⟩ := hω
  rw [abs_of_nonneg h0] at h1 h2
  exact ⟨h1, h2⟩

/-- **Soundness of the phase-sector check**: at every `ω ≥ 0` of the band, `i ω I - A` is
invertible and `-H (i ω) i j` lies in `phaseSector t`. -/
theorem neg_mem_phaseSector_of_phaseSectorOn {i : Fin p} {j : Fin m} {B : FreqBand} {t : ℚ}
    (h : G.phaseSectorOn i j B t = true) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    IsUnit (((ω : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) - G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      -G.toSystem.transferFunction ((ω : ℂ) * I) i j ∈ phaseSector t := by
  simp only [phaseSectorOn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hlo⟩, hQ⟩, hP₁⟩, hP₂⟩ := h
  obtain ⟨hq, hU⟩ := G.gainDen_pos_of_rootFreeOn hc hlo hQ hω
  refine ⟨hU, (G.neg_mem_phaseSector_iff hc i j t hq.ne').2 ⟨?_, ?_⟩⟩
  · rw [← eval_map_algebraMap]; exact eval_nonneg_of_nonnegOn hP₁ (mem_bandSet h0 hω)
  · rw [← eval_map_algebraMap]; exact eval_nonneg_of_nonnegOn hP₂ (mem_bandSet h0 hω)

/-- **Phase-sector verdict**: `phaseSectorOn`, or a rational `ω ≥ 0` of the band that passes
`pointOk` and at which `P₁ < 0` or `P₂ < 0`, searched among `witnessCandidates` for `P₁` and
`P₂`. -/
@[expose] def phaseSectorVerdict (i : Fin p) (j : Fin m) (B : FreqBand) (t : ℚ) : GainVerdict :=
  .ofCheck (G.phaseSectorOn i j B t) fun _ =>
    let P := G.sectorPolys i j t
    (witnessCandidates P.1 B ++ witnessCandidates P.2 B).find? fun ω =>
      decide (0 ≤ ω) && G.pointOk B ω && (decide (evalAt P.1 ω < 0) || decide (evalAt P.2 ω < 0))

/-- **The phase-sector verdict is correct**: proved means `-H (i ω) i j ∈ phaseSector t` at every
`ω ≥ 0` of the band; `violated ω` means that `ω ≥ 0` is in the band, `i ω I - A` is invertible
and `-H (i ω) i j ∉ phaseSector t`. -/
theorem phaseSectorVerdict_holds (i : Fin p) (j : Fin m) (B : FreqBand) (t : ℚ) :
    (G.phaseSectorVerdict i j B t).Holds G B
      fun ω => 0 ≤ ω → -G.toSystem.transferFunction ((ω : ℂ) * I) i j ∈ phaseSector t := by
  unfold phaseSectorVerdict GainVerdict.ofCheck
  split_ifs with h
  · exact fun ω hω h0 => (G.neg_mem_phaseSector_of_phaseSectorOn h h0 hω).2
  · split
    · next ω hw =>
      have hf := List.find?_some hw
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨h0, hp⟩, hneg⟩ := hf
      obtain ⟨hB, hU, -⟩ := G.sq_norm_eq_sqGainAt hp i j
      have hc : G.resolventOk = true := by
        simp only [pointOk, Bool.and_eq_true] at hp
        exact hp.1.1
      refine ⟨hB, hU, fun hs => ?_⟩
      have h0' : (0 : ℝ) ≤ ω := by exact_mod_cast h0
      obtain ⟨hs₁, hs₂⟩ :=
        (G.neg_mem_phaseSector_iff hc i j t ((G.gainDen_ne_zero_iff hc ω).2 hU)).1 (hs h0')
      rw [aeval_ratCast] at hs₁ hs₂
      rcases hneg with hn | hn
      · exact absurd hs₁ (not_le.2 (by exact_mod_cast hn))
      · exact absurd hs₂ (not_le.2 (by exact_mod_cast hn))
    · trivial

/-! ### Crossover bands -/

/-- A nonzero value at `x ≠ 0` of the polynomial with the leading zero coefficients of `cs`
removed is a nonzero value of `cs`. -/
private theorem aeval_ne_zero_of_dropWhile {cs : List ℚ} {x : ℝ} (hx : x ≠ 0)
    (h : aeval x (ofCoeffList (cs.dropWhile (· == 0))) ≠ 0) : aeval x (ofCoeffList cs) ≠ 0 := by
  induction cs with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      rw [List.dropWhile_cons_of_pos (by simp)] at h
      rw [ofCoeffList_cons, map_add, map_mul, aeval_C, aeval_X, map_zero, zero_add]
      exact mul_ne_zero hx (ih h)
    · rwa [List.dropWhile_cons_of_neg (by simpa using ha)] at h

/-- **Crossover-band check.** For the entry `(i, j)`: `N - γ₁² Q ≥ 0` for `ω² ∈ [0, ω₁²]`, where
`Q` without its factor `uᵏ` at `u = 0` has no root (so poles at `s = 0` are allowed), and
`gainLe` with `γ₂²` on `|ω| ≥ ω₂`. -/
@[expose] def crossoverIn (i : Fin p) (j : Fin m) (ω₁ ω₂ γ₁sq γ₂sq : ℚ) : Bool :=
  G.resolventOk && rootFreeOn (G.gainDen.dropWhile (· == 0)) 0 (some (ω₁ * ω₁)) &&
    nonnegOn (CoeffList.sub (G.gainNum i j) (CoeffList.smul γ₁sq G.gainDen)) 0 (some (ω₁ * ω₁)) &&
    G.gainLe i j ⟨ω₂, none⟩ γ₂sq

/-- Below the band: `γ₁² < ‖H (i ω) i j‖²` for `0 < ω < ω₁`. -/
private theorem lt_sq_norm_of_crossoverIn {i : Fin p} {j : Fin m} {ω₁ ω₂ γ₁sq γ₂sq : ℚ}
    (h : G.crossoverIn i j ω₁ ω₂ γ₁sq γ₂sq = true) {ω : ℝ} (h0 : 0 < ω) (h1 : ω < ω₁) :
    (γ₁sq : ℝ) < ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 := by
  simp only [crossoverIn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hQ⟩, hP⟩, -⟩ := h
  have hω2 : ω ^ 2 < ((ω₁ * ω₁ : ℚ) : ℝ) := by push_cast; nlinarith
  have hQ0 : aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0 := by
    refine aeval_ne_zero_of_dropWhile (by positivity) ?_
    rw [← eval_map_algebraMap]
    exact eval_ne_zero_of_rootFreeOn hQ ⟨by push_cast; positivity, fun b hb => by
      rw [Option.mem_def, Option.some.injEq] at hb; subst hb; exact hω2.le⟩
  have hq : 0 < aeval (ω ^ 2) (ofCoeffList G.gainDen) :=
    lt_of_le_of_ne (by rw [gainDen, ← normSq_aeval]; exact normSq_nonneg _) hQ0.symm
  have hP' := eval_pos_of_nonnegOn hP (x := ω ^ 2) (by push_cast; positivity)
    (fun b hb => by rw [Option.mem_def, Option.some.injEq] at hb; subst hb; exact hω2)
  rw [eval_map_algebraMap] at hP'
  simp only [CoeffList.ofCoeffList_sub, CoeffList.ofCoeffList_smul, map_sub, map_mul, aeval_C,
    eq_ratCast, sub_pos] at hP'
  rw [G.sq_norm_transferFunction hc i j ((G.gainDen_ne_zero_iff hc ω).1 hQ0), lt_div_iff₀ hq]
  exact hP'

/-- Above the band: `‖H (i ω) i j‖² < γ₂²` for `ω > ω₂`. -/
private theorem sq_norm_lt_of_crossoverIn {i : Fin p} {j : Fin m} {ω₁ ω₂ γ₁sq γ₂sq : ℚ}
    (h : G.crossoverIn i j ω₁ ω₂ γ₁sq γ₂sq = true) {ω : ℝ} (h2 : (ω₂ : ℝ) < ω) :
    ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 < γ₂sq := by
  simp only [crossoverIn, gainLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨hc, hlo⟩, hQ⟩, hP⟩⟩ := h
  have hlo' : (0 : ℝ) ≤ ω₂ := by exact_mod_cast hlo
  have hω : (⟨ω₂, none⟩ : FreqBand).Mem ω :=
    ⟨by rw [abs_of_pos (by linarith)]; exact h2.le, fun b hb => by simp at hb⟩
  obtain ⟨hq, hU⟩ := G.gainDen_pos_of_rootFreeOn hc hlo hQ hω
  have hP' := eval_pos_of_nonnegOn hP (x := ω ^ 2) (by push_cast; nlinarith)
    (by simp [FreqBand.sqHi])
  rw [eval_map_algebraMap] at hP'
  simp only [CoeffList.ofCoeffList_sub, CoeffList.ofCoeffList_smul, map_sub, map_mul, aeval_C,
    eq_ratCast, sub_pos] at hP'
  rw [G.sq_norm_transferFunction hc i j hU, div_lt_iff₀ hq]
  exact hP'

/-- **Soundness of the crossover-band check**: every `ω > 0` with
`γ₂² ≤ ‖H (i ω) i j‖² ≤ γ₁²` lies in `[ω₁, ω₂]`. With `γ₁ = γ₂ = 1`, every gain crossover does. -/
theorem mem_Icc_of_crossoverIn {i : Fin p} {j : Fin m} {ω₁ ω₂ γ₁sq γ₂sq : ℚ}
    (h : G.crossoverIn i j ω₁ ω₂ γ₁sq γ₂sq = true) {ω : ℝ} (h0 : 0 < ω)
    (h₁ : ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 ≤ γ₁sq)
    (h₂ : (γ₂sq : ℝ) ≤ ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2) :
    (ω₁ : ℝ) ≤ ω ∧ ω ≤ ω₂ :=
  ⟨le_of_not_gt fun h1 => absurd h₁ (not_le.2 (G.lt_sq_norm_of_crossoverIn h h0 h1)),
    le_of_not_gt fun h2 => absurd h₂ (not_le.2 (G.sq_norm_lt_of_crossoverIn h h2))⟩

/-! ### Phase margins -/

/-- **Phase-margin check** for the loop gains `K H i j` with `K ∈ [k₋, k₊]`: `0 < k₋`, `0 ≤ t`,
`crossoverIn` with `γ₁² = 1 / k₋²` and `γ₂² = 1 / k₊²`, and `phaseSectorOn` on `[ω₁, ω₂]`. -/
@[expose] def phaseMarginGe (i : Fin p) (j : Fin m) (ω₁ ω₂ kmin kmax t : ℚ) : Bool :=
  decide (0 < kmin) && decide (0 ≤ t) &&
    G.crossoverIn i j ω₁ ω₂ (1 / (kmin * kmin)) (1 / (kmax * kmax)) &&
    G.phaseSectorOn i j ⟨ω₁, some ω₂⟩ t

/-- **Phase margin at every crossover, for every gain in the interval.** If the phase-margin check
accepts, then for every real `K ∈ [k₋, k₊]` and every `ω > 0` with `‖K H (i ω) i j‖ = 1`,
`ω ∈ [ω₁, ω₂]` and `arctan t ≤ arg (-K H (i ω) i j)`: the phase margin is at least `arctan t`. -/
theorem phaseMargin_of_phaseMarginGe {i : Fin p} {j : Fin m} {ω₁ ω₂ kmin kmax t : ℚ}
    (h : G.phaseMarginGe i j ω₁ ω₂ kmin kmax t = true) {K : ℝ} (hK₁ : (kmin : ℝ) ≤ K)
    (hK₂ : K ≤ kmax) {ω : ℝ} (h0 : 0 < ω)
    (hc : ‖(K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ = 1) :
    (ω₁ : ℝ) ≤ ω ∧ ω ≤ ω₂ ∧
      Real.arctan t ≤ arg (-((K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j)) := by
  simp only [phaseMarginGe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, ht⟩, hX⟩, hS⟩ := h
  have hk' : (0 : ℝ) < kmin := by exact_mod_cast hk
  have hK : 0 < K := hk'.trans_le hK₁
  set x := ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖
  have hx : K * x = 1 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hK.le] at hc; exact hc
  have hx2 : x ^ 2 = 1 / K ^ 2 := by field_simp; nlinarith
  have e₁ : 1 / K ^ 2 ≤ 1 / ((kmin : ℝ) * kmin) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e₂ : 1 / ((kmax : ℝ) * kmax) ≤ 1 / K ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hb := G.mem_Icc_of_crossoverIn hX h0 (by rw [hx2]; push_cast; exact e₁)
    (by rw [hx2]; push_cast; exact e₂)
  have hω : (⟨ω₁, some ω₂⟩ : FreqBand).Mem ω :=
    ⟨by rw [abs_of_pos h0]; exact hb.1, fun b hb' => by
      rw [Option.mem_def, Option.some.injEq] at hb'; subst hb'; rw [abs_of_pos h0]; exact hb.2⟩
  have hsec := (G.neg_mem_phaseSector_of_phaseSectorOn hS h0.le hω).2
  refine ⟨hb.1, hb.2, (arctan_le_arg_iff (by exact_mod_cast ht) ?_).2 ?_⟩
  · rw [neg_ne_zero]; exact fun h0' => by simp [h0'] at hc
  · rw [← mul_neg]; exact ofReal_mul_mem_phaseSector hK hsec

/-! ### Refutations -/

/-- **Phase-margin refutation** on `[a, b]` for the slope `t`: `0 < a < b`, `0 ≤ t`, both ends pass
`pointOk`, their squared gains `sqGainAt` lie on both sides of `1`, `Q` has no root for
`ω² ∈ [a², b²]`, and `P₁ < 0` or `P₂ < 0` on all of `[a, b]` (`Cslib.RealRoot.negIcc`). -/
@[expose] def phaseMarginRefuted (i : Fin p) (j : Fin m) (a b t : ℚ) : Bool :=
  decide (0 < a ∧ a < b) && decide (0 ≤ t) && G.pointOk ⟨a, some b⟩ a &&
    G.pointOk ⟨a, some b⟩ b && rootFreeOn G.gainDen (a * a) (some (b * b)) &&
    decide ((G.sqGainAt i j a - 1) * (G.sqGainAt i j b - 1) ≤ 0) &&
    (negIcc (G.sectorPolys i j t).1 a b || negIcc (G.sectorPolys i j t).2 a b)

/-- **A crossover with a smaller phase margin.** If the refutation check accepts, then the loop has
a gain crossover `ω ∈ [a, b]` (`‖H (i ω) i j‖ = 1`) with `arg (-H (i ω) i j) < arctan t`. -/
theorem exists_crossover_of_phaseMarginRefuted {i : Fin p} {j : Fin m} {a b t : ℚ}
    (h : G.phaseMarginRefuted i j a b t = true) :
    ∃ ω : ℝ, (a : ℝ) ≤ ω ∧ ω ≤ b ∧ ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ = 1 ∧
      arg (-G.toSystem.transferFunction ((ω : ℂ) * I) i j) < Real.arctan t := by
  simp only [phaseMarginRefuted, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha0, hab⟩, ht⟩, hpa⟩, hpb⟩, hQ⟩, hsign⟩, hneg⟩ := h
  have hc : G.resolventOk = true := by
    simp only [pointOk, Bool.and_eq_true] at hpa
    exact hpa.1.1
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  -- `Q (ω²) ≠ 0` on `[a, b]`
  have hQne : ∀ ω ∈ Icc (a : ℝ) b, aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0 := by
    rintro ω ⟨h1, h2⟩
    rw [← eval_map_algebraMap]
    exact eval_ne_zero_of_rootFreeOn hQ ⟨by push_cast; nlinarith, fun b' hb' => by
      rw [Option.mem_def, Option.some.injEq] at hb'; subst hb'; push_cast; nlinarith⟩
  set f : ℝ → ℝ := fun ω =>
    aeval (ω ^ 2) (ofCoeffList (G.gainNum i j)) / aeval (ω ^ 2) (ofCoeffList G.gainDen)
  have hf : ∀ ω ∈ Icc (a : ℝ) b, ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 = f ω :=
    fun ω hω => G.sq_norm_transferFunction hc i j ((G.gainDen_ne_zero_iff hc ω).1 (hQne ω hω))
  have hfa : f a = G.sqGainAt i j a := by
    rw [← hf a ⟨le_rfl, hab'⟩, (G.sq_norm_eq_sqGainAt hpa i j).2.2]
  have hfb : f b = G.sqGainAt i j b := by
    rw [← hf b ⟨hab', le_rfl⟩, (G.sq_norm_eq_sqGainAt hpb i j).2.2]
  have hcont : ContinuousOn f (uIcc (a : ℝ) b) := by
    rw [uIcc_of_le hab']
    refine ContinuousOn.div ?_ ?_ hQne <;>
      exact ((Polynomial.continuous_aeval _).comp (continuous_pow 2)).continuousOn
  have hsign' : ((G.sqGainAt i j a : ℝ) - 1) * ((G.sqGainAt i j b : ℝ) - 1) ≤ 0 := by
    exact_mod_cast hsign
  have h1 : (1 : ℝ) ∈ uIcc (f a) (f b) := by
    rw [hfa, hfb, mem_uIcc]
    by_contra hn
    push Not at hn
    obtain ⟨hn₁, hn₂⟩ := hn
    rcases le_or_gt (G.sqGainAt i j a : ℝ) 1 with hx | hx
    · have hy := hn₁ hx
      have hx' := hn₂ hy.le
      nlinarith
    · rcases le_or_gt (G.sqGainAt i j b : ℝ) 1 with hy | hy
      · linarith [hn₂ hy]
      · nlinarith
  obtain ⟨ω, hω, hfω⟩ := intermediate_value_uIcc hcont h1
  rw [uIcc_of_le hab'] at hω
  have hnorm : ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ = 1 := by
    have := (hf ω hω).trans hfω
    nlinarith [norm_nonneg (G.toSystem.transferFunction ((ω : ℂ) * I) i j)]
  refine ⟨ω, hω.1, hω.2, hnorm, lt_of_not_ge fun hle => ?_⟩
  have hne : -G.toSystem.transferFunction ((ω : ℂ) * I) i j ≠ 0 := by
    rw [neg_ne_zero]; intro h0; rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  obtain ⟨hs₁, hs₂⟩ := (G.neg_mem_phaseSector_iff hc i j t (hQne ω hω)).1
    ((arctan_le_arg_iff (by exact_mod_cast ht) hne).1 hle)
  rcases hneg with hn | hn
  · exact absurd hs₁ (not_le.2 (by
      rw [← eval_map_algebraMap]; exact eval_neg_of_negIcc hn hω.1 hω.2))
  · exact absurd hs₂ (not_le.2 (by
      rw [← eval_map_algebraMap]; exact eval_neg_of_negIcc hn hω.1 hω.2))

end RatLTI

end Cslib.LinearAlgebra
