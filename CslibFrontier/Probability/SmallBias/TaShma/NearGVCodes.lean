/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
public import CslibFrontier.Probability.SmallBias.TaShma.Construction
import CslibFrontier.Foundations.Probability.BinaryEntropy

/-!
# Near-Gilbert-Varshamov `ε`-balanced binary linear codes from Ta-Shma small-bias sets

This module bridges small-bias sample spaces to `ε`-balanced binary linear codes over `ZMod 2`
([Ta-Shma, Section 1, pp. 1-2 and Section 2.1, p. 10][TaShma2017]), instantiates the bridge on
`taShmaFixedAlpha` and `taShmaNearOptimal`, and compares the resulting rates against the
non-constructive Gilbert-Varshamov bound near relative distance `1 / 2`:

1. **`ε`-balanced binary linear codes (`Cslib.Code.IsEpsBalancedCode`):**
   A binary linear code `C : Submodule (ZMod 2) (ι → ZMod 2)` is `ε`-balanced when every nonzero
   codeword has Hamming weight in `[(1 - ε) |ι| / 2, (1 + ε) |ι| / 2]`. Consequently, any two
   distinct codewords lie at distance within `(1 ± ε) |ι| / 2`
   (`IsEpsBalancedCode.hammingDist_bounds`),
   the minimum distance is at least `⌈(1 - ε) |ι| / 2⌉₊` (`IsEpsBalancedCode.le_minDist`), and the
   relative minimum distance is at least `(1 - ε) / 2` (`IsEpsBalancedCode.relMinDist_ge`).
2. **Exact correspondence with small-bias sample spaces (`Cslib.BitString.sampleLinearCode`):**
   Transporting `Cslib.BitString.sampleCode G` along `Cslib.BitString.linearMapZModEquiv` produces
   a `(ZMod 2)`-linear code `sampleLinearCode G : Submodule (ZMod 2) (σ → ZMod 2)`. For `ε < 1`,
   `G` is `ε`-biased iff `sampleLinearCode G` has full dimension `|ι|` and is `ε`-balanced
   (`isSmallBias_iff_isEpsBalancedCode`), giving exact dimension `finrank (ZMod 2) = |ι|`
   (`finrank_sampleLinearCode_eq`), exact rate `|ι| / |σ|` (`rate_sampleLinearCode_eq`), and
   minimum distance at least `⌈(1 - ε) |σ| / 2⌉₊` (`le_minDist_sampleLinearCode`). Conversely,
   every `k`-dimensional `ε`-balanced binary linear code arises as `sampleLinearCode G` of an
   `ε`-biased sample space on `BitString k` (`exists_sampleSpace_of_isEpsBalancedCode`).
3. **Ta-Shma near-GV balanced binary linear codes (`Cslib.BitString.taShmaFixedAlphaCode`,
   `Cslib.BitString.taShmaBalancedCode`):**
   Instantiating `sampleLinearCode` on `taShmaFixedAlpha` and `taShmaNearOptimal` gives
   `[N, k, ≥ (1 - ε) N / 2]_2` `ε`-balanced binary linear codes of rate `Ω_α(ε ^ (2 + α))`
   (`rate_taShmaFixedAlphaCode_ge`) and
   `Ω(ε ^ 2 * 2 ^ (-O((log₂(1 / ε)) ^ (2/3) * (log₂ log₂(1 / ε)) ^ (1/3))))`
   (`rate_taShmaBalancedCode_precision_ge`).
4. **Gilbert-Varshamov rate near `1 / 2` (`Cslib.Code.gvRate_near_half`,
   `Cslib.Code.exists_gvLinearCode_near_half`):**
   Proves the two-sided quadratic bound
   `ε ^ 2 / (2 * log 2) ≤ 1 - H₂((1 - ε) / 2) / log 2 ≤ ε ^ 2 / log 2` for all `ε ∈ [0, 1]` and
   instantiates `Cslib.Code.exists_linearCode_of_le_entropyRate` at relative distance `(1 - ε) / 2`,
   showing the non-constructive GV rate is `Θ(ε ^ 2)`.

The instantiated codes `taShmaFixedAlphaCode` and `taShmaBalancedCode` are `noncomputable`
mathematical submodules inherited from `taShmaFixedAlpha` and `taShmaNearOptimal`. This module
certifies only their balance, exact dimension, minimum distance, and rate bounds; polynomial-time
generator-matrix constructibility ([Ta-Shma, Definition 5 and Claim 23][TaShma2017]) is not
certified here.

## Main definitions

* `Cslib.Code.IsEpsBalancedCode`: `ε`-balanced binary linear code predicate.
* `Cslib.BitString.sampleLinearCode`: `(ZMod 2)`-linear code associated to a sample space `G`.
* `Cslib.BitString.taShmaFixedAlphaCode`, `Cslib.BitString.taShmaBalancedCode`: near-GV
  `ε`-balanced binary linear codes instantiated from Ta-Shma Theorems 1 and 2 (`noncomputable`).

## Main results

* `Cslib.Code.IsEpsBalancedCode.le_minDist`, `Cslib.Code.IsEpsBalancedCode.relMinDist_ge`:
  minimum-distance and relative-distance lower bounds for `ε`-balanced binary linear codes.
* `Cslib.Code.gvRate_near_half`, `Cslib.Code.exists_gvLinearCode_near_half`: quadratic Taylor
  sandwich `Θ(ε ^ 2)` for the binary Gilbert-Varshamov rate at relative distance `(1 - ε) / 2`.
* `Cslib.BitString.finrank_sampleLinearCode_eq`,
  `Cslib.BitString.isSmallBias_iff_isEpsBalancedCode`,
  `Cslib.BitString.exists_sampleSpace_of_isEpsBalancedCode`,
  `Cslib.BitString.rate_sampleLinearCode_eq`, `Cslib.BitString.le_minDist_sampleLinearCode`:
  exact equivalence between `ε`-biased sets and `ε`-balanced binary linear codes.
* `Cslib.BitString.isEpsBalancedCode_taShmaFixedAlphaCode`,
  `Cslib.BitString.finrank_taShmaFixedAlphaCode`, `Cslib.BitString.rate_taShmaFixedAlphaCode_ge`,
  `Cslib.BitString.isEpsBalancedCode_taShmaBalancedCode_precision`,
  `Cslib.BitString.finrank_taShmaBalancedCode_precision`,
  `Cslib.BitString.rate_taShmaBalancedCode_precision_ge`: near-GV `[N, k, ≥ (1 - ε) N / 2]_2`
  balanced binary linear code parameters from [Ta-Shma, Theorems 1-2, pp. 2 and 8][TaShma2017]
  (mathematical constructions only; polynomial-time constructibility is not certified here).

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 1 (pp. 1-2, 8) and Section 2.1 (p. 10).
* [E. N. Gilbert, *A comparison of signalling alphabets*][Gilbert1952].
* [R. R. Varshamov, *Estimate of the number of signals in error correcting codes*][Varshamov1957].
* [N. Alon, J. Bruck, J. Naor, M. Naor, R. M. Roth, *Construction of asymptotically good low-rate
  error-correcting codes through pseudo-random graphs*][AlonBruckNaorNaorRoth1992].
* Builds on `CslibFrontier.Foundations.Data.BitString.ZModSpace` (Christian Reitwiessner, Samuel
  Schlesinger), `CslibFrontier.Foundations.Data.Code.GilbertVarshamov` (Sam McGuire, Brandon Weeks),
  `CslibFrontier.Foundations.Probability.BinaryEntropy`, and
  `CslibFrontier.Probability.SmallBias.TaShma.Construction` (Samuel Schlesinger), resting
  transitively on `CslibFrontier.Probability.SmallBias.Code` (Christian Reitwiessner) and
  `CslibFrontier.Foundations.Data.Code.Linear` (Samuel Schlesinger).
-/

public section

namespace Cslib.Code

open Real

section EpsBalanced

variable {ι : Type*} [Fintype ι]

/-- A binary linear code `C : Submodule (ZMod 2) (ι → ZMod 2)` is *`ε`-balanced* if every nonzero
codeword has Hamming weight between `(1 - ε) * |ι| / 2` and `(1 + ε) * |ι| / 2`
([Ta-Shma, Section 1, p. 2][TaShma2017]). -/
def IsEpsBalancedCode (C : Submodule (ZMod 2) (ι → ZMod 2)) (ε : ℝ) : Prop :=
  ∀ c ∈ C, c ≠ 0 →
    (1 - ε) * Fintype.card ι / 2 ≤ hammingNorm c ∧
      (hammingNorm c : ℝ) ≤ (1 + ε) * Fintype.card ι / 2

/-- Unfolding characterization of `IsEpsBalancedCode`. -/
theorem isEpsBalancedCode_iff (C : Submodule (ZMod 2) (ι → ZMod 2)) (ε : ℝ) :
    IsEpsBalancedCode C ε ↔
      ∀ c ∈ C, c ≠ 0 →
        (1 - ε) * Fintype.card ι / 2 ≤ hammingNorm c ∧
          (hammingNorm c : ℝ) ≤ (1 + ε) * Fintype.card ι / 2 :=
  Iff.rfl

namespace IsEpsBalancedCode

variable {C : Submodule (ZMod 2) (ι → ZMod 2)} {ε δ : ℝ}

/-- Monotonicity of `IsEpsBalancedCode` in the balance parameter `ε`. -/
theorem mono (hC : IsEpsBalancedCode C ε) (hεδ : ε ≤ δ) : IsEpsBalancedCode C δ := by
  intro c hc hc0
  obtain ⟨hlo, hhi⟩ := hC c hc hc0
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Distinct codewords of an `ε`-balanced binary linear code lie at Hamming distance within
`[(1 - ε) |ι| / 2, (1 + ε) |ι| / 2]`. -/
theorem hammingDist_bounds (hC : IsEpsBalancedCode C ε) {c₁ c₂ : ι → ZMod 2}
    (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    (1 - ε) * Fintype.card ι / 2 ≤ hammingDist c₁ c₂ ∧
      (hammingDist c₁ c₂ : ℝ) ≤ (1 + ε) * Fintype.card ι / 2 := by
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
  exact hC (c₂ - c₁) (C.sub_mem h₂ h₁) (sub_ne_zero.mpr hne.symm)

/-- An `ε`-balanced binary linear code has minimum distance at least `⌈(1 - ε) |ι| / 2⌉₊`. -/
theorem le_minDist (hC : IsEpsBalancedCode C ε) :
    (⌈(1 - ε) * Fintype.card ι / 2⌉₊ : ℕ∞) ≤ minDist (C : Set (ι → ZMod 2)) := by
  rw [le_minDist_iff_hammingNorm]
  intro c hc hc0
  exact_mod_cast Nat.ceil_le.mpr (hC c hc hc0).1

/-- Every nonzero codeword of an `ε`-balanced binary linear code has relative Hamming weight at
least `(1 - ε) / 2`. -/
theorem relMinDist_ge (hC : IsEpsBalancedCode C ε) {c : ι → ZMod 2}
    (hc : c ∈ C) (hc0 : c ≠ 0) :
    (1 - ε) / 2 ≤ (hammingNorm c : ℝ) / Fintype.card ι := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hc0
  have : Nonempty ι := ⟨i⟩
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hpos]
  linarith [(hC c hc hc0).1]

end IsEpsBalancedCode

end EpsBalanced

section GilbertVarshamovNearHalf

/-- **Quadratic Taylor bounds on the binary Gilbert-Varshamov rate near relative distance `1 / 2`**:
for every `ε ∈ [0, 1]`,
`ε ^ 2 / (2 * log 2) ≤ 1 - H₂((1 - ε) / 2) / log 2 ≤ ε ^ 2 / log 2`,
where `H₂ = Real.qaryEntropy 2 = Real.binEntropy` is measured in nats. -/
theorem gvRate_near_half {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / (2 * log 2) ≤ 1 - qaryEntropy 2 ((1 - ε) / 2) / log 2 ∧
      1 - qaryEntropy 2 ((1 - ε) / 2) / log 2 ≤ ε ^ 2 / log 2 := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  rw [qaryEntropy_two]
  constructor
  · have hpin := Cslib.Probability.two_mul_sub_half_sq_le_log_two_sub_binEntropy
      (p := (1 - ε) / 2) (by linarith) (by linarith)
    have hsq : 2 * ((1 - ε) / 2 - 1 / 2) ^ 2 = ε ^ 2 / 2 := by ring
    rw [hsq] at hpin
    have hdiv := div_le_div_of_nonneg_right hpin hlog2.le
    rwa [div_div, sub_div, div_self hlog2.ne'] at hdiv
  · rcases hε1.eq_or_lt with rfl | hlt
    · simp only [sub_self, zero_div, binEntropy_zero, sub_zero, one_pow]
      have hle : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos two_pos]
      exact (le_div_iff₀ hlog2).mpr (by linarith)
    · have h1m : 0 < 1 - ε := sub_pos.mpr hlt
      have h1p : 0 < 1 + ε := by linarith
      have hlog_m : log (1 - ε) ≤ -ε := by linarith [log_le_sub_one_of_pos h1m]
      have hlog_p : log (1 + ε) ≤ ε := by linarith [log_le_sub_one_of_pos h1p]
      have hgap : log 2 - binEntropy ((1 - ε) / 2) =
          (1 - ε) / 2 * log (1 - ε) + (1 + ε) / 2 * log (1 + ε) := by
        rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog,
          show 1 - (1 - ε) / 2 = (1 + ε) / 2 by ring,
          log_div h1m.ne' two_ne_zero, log_div h1p.ne' two_ne_zero]
        ring
      have hub : log 2 - binEntropy ((1 - ε) / 2) ≤ ε ^ 2 := by
        rw [hgap]
        nlinarith [mul_le_mul_of_nonneg_left hlog_m (by linarith : (0 : ℝ) ≤ (1 - ε) / 2),
          mul_le_mul_of_nonneg_left hlog_p (by linarith : (0 : ℝ) ≤ (1 + ε) / 2)]
      rw [show 1 - binEntropy ((1 - ε) / 2) / log 2 = (log 2 - binEntropy ((1 - ε) / 2)) / log 2 by
        field_simp [hlog2.ne']]
      exact div_le_div_of_nonneg_right hub hlog2.le

/-- **Binary Gilbert-Varshamov existence at relative distance `(1 - ε) / 2`**: instantiating
`Cslib.Code.exists_linearCode_of_le_entropyRate` over `ZMod 2` with `gvRate_near_half` produces a
binary linear code of dimension `k` and minimum distance strictly greater than `⌊(1 - ε) / 2 * n⌋₊`
whenever `k < n * (ε ^ 2 / (2 * log 2)) + 1`. -/
theorem exists_gvLinearCode_near_half (n k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hk : (k : ℝ) < n * (ε ^ 2 / (2 * log 2)) + 1) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) C = k ∧
        (⌊(1 - ε) / 2 * n⌋₊ : ℕ∞) < minDist (C : Set (Fin n → ZMod 2)) := by
  have hθ : (1 - ε) / 2 ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) := by
    rw [ZMod.card 2]
    norm_num
    exact ⟨by linarith, by linarith⟩
  refine exists_linearCode_of_le_entropyRate (ZMod 2) hθ ?_
  rw [ZMod.card 2]
  have hgv := (gvRate_near_half hε0 hε1).1
  have hmul : (n : ℝ) * (ε ^ 2 / (2 * log 2)) ≤
      (n : ℝ) * (1 - qaryEntropy 2 ((1 - ε) / 2) / log 2) :=
    mul_le_mul_of_nonneg_left hgv (Nat.cast_nonneg n)
  simpa only [Nat.cast_ofNat] using hk.trans_le (by linarith)

end GilbertVarshamovNearHalf

end Cslib.Code

namespace Cslib.BitString

open Finset Probability Cslib.Code
open scoped BigOperators Cslib.BitString

section SampleLinearCodeBridge

variable {σ ι : Type*}

/-- `toZModSpace` preserves Hamming weight. -/
@[simp, scoped grind =]
theorem hammingNorm_toZModSpace [Fintype σ] (x : σ → Bool) :
    hammingNorm (toZModSpace σ x) = hammingNorm x := by
  simp only [hammingNorm, toZModSpace_apply]
  exact congrArg Finset.card <| filter_congr fun s _ =>
    map_ne_zero_iff bitEquiv.symm bitEquiv.symm.injective

/-- The `(ZMod 2)`-linear code of a sample space `G : σ → ι → Bool`: the range of
`sampleCode G` transported from `Bool` to `ZMod 2` via `linearMapZModEquiv`. -/
def sampleLinearCode [Fintype ι] (G : σ → ι → Bool) :
    Submodule (ZMod 2) (σ → ZMod 2) :=
  LinearMap.range (linearMapZModEquiv ι σ (sampleCode G))

/-- Unfolding formula for `sampleLinearCode`. -/
@[simp, scoped grind =]
theorem sampleLinearCode_eq [Fintype ι] (G : σ → ι → Bool) :
    sampleLinearCode G = LinearMap.range (linearMapZModEquiv ι σ (sampleCode G)) := by
  rfl

/-- Membership in `sampleLinearCode G` as the `ZMod 2` image of `sampleCode G v`. -/
theorem mem_sampleLinearCode [Fintype ι] {G : σ → ι → Bool} {c : σ → ZMod 2} :
    c ∈ sampleLinearCode G ↔ ∃ v : ι → Bool, toZModSpace σ (sampleCode G v) = c := by
  rw [sampleLinearCode_eq, LinearMap.mem_range]
  refine ⟨fun ⟨m, hm⟩ => ⟨(toZModSpace ι).symm m, by rwa [← linearMapZModEquiv_apply]⟩,
    fun ⟨v, hv⟩ => ⟨toZModSpace ι v, ?_⟩⟩
  rwa [linearMapZModEquiv_toZModSpace]

/-- Membership in `sampleLinearCode G` directly as `(ZMod 2)`-dot products against the rows
`toZModSpace ι (G s)`. -/
theorem mem_sampleLinearCode_iff_dotProduct [Fintype ι] {G : σ → ι → Bool} {c : σ → ZMod 2} :
    c ∈ sampleLinearCode G ↔ ∃ m : ι → ZMod 2, (fun s => m ⬝ᵥ toZModSpace ι (G s)) = c := by
  rw [sampleLinearCode_eq, LinearMap.mem_range]
  refine exists_congr fun m => ?_
  have hfun : linearMapZModEquiv ι σ (sampleCode G) m = fun s => m ⬝ᵥ toZModSpace ι (G s) := by
    funext s
    rw [linearMapZModEquiv_apply, toZModSpace_apply, sampleCode_apply,
      ← toZModSpace_dotProduct, (toZModSpace ι).apply_symm_apply]
  rw [hfun]

/-- `sampleLinearCode G` has full dimension `|ι|` iff `sampleCode G` is injective. -/
theorem finrank_sampleLinearCode_eq_iff_injective [Fintype ι] (G : σ → ι → Bool) :
    Module.finrank (ZMod 2) (sampleLinearCode G) = Fintype.card ι ↔
      Function.Injective (sampleCode G) := by
  set f := linearMapZModEquiv ι σ (sampleCode G)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hker : Module.finrank (ZMod 2) (LinearMap.ker f) = 0 ↔ Function.Injective f := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
  have hinj : Function.Injective f ↔ Function.Injective (sampleCode G) := by
    refine ⟨fun hf u v huv => (toZModSpace ι).injective (hf ?_),
      fun hG m₁ m₂ hm => (toZModSpace ι).symm.injective
        (hG ((toZModSpace σ).injective (by rwa [← linearMapZModEquiv_apply,
          ← linearMapZModEquiv_apply])))⟩
    rw [linearMapZModEquiv_toZModSpace, linearMapZModEquiv_toZModSpace, huv]
  rw [sampleLinearCode_eq]
  change Module.finrank (ZMod 2) (LinearMap.range f) = Fintype.card ι ↔ _
  rw [← hinj, ← hker]
  omega

/-- An `ε`-biased sample space with `ε < 1` induces an injective linear encoding `sampleCode G`. -/
theorem injective_sampleCode_of_isSmallBias [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]
    {G : σ → ι → Bool} {ε : ℝ} (hG : IsSmallBias ε ((PMF.uniformOfFintype σ).map G))
    (hε : ε < 1) : Function.Injective (sampleCode G) := by
  intro u v huv
  by_contra hne
  have hdist := ((isSmallBias_map_iff_hammingDist_sampleCode G).mp hG u v hne).1
  rw [huv, hammingDist_self, Nat.cast_zero] at hdist
  have hpos : (0 : ℝ) < (1 - ε) * Fintype.card σ / 2 := by
    have hcard : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  linarith

/-- **Exact dimension of `sampleLinearCode G`**: for any `ε`-biased sample space `G` with `ε < 1`,
`Module.finrank (ZMod 2) (sampleLinearCode G) = Fintype.card ι`. -/
theorem finrank_sampleLinearCode_eq [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]
    {G : σ → ι → Bool} {ε : ℝ} (hG : IsSmallBias ε ((PMF.uniformOfFintype σ).map G))
    (hε : ε < 1) :
    Module.finrank (ZMod 2) (sampleLinearCode G) = Fintype.card ι :=
  (finrank_sampleLinearCode_eq_iff_injective G).mpr (injective_sampleCode_of_isSmallBias hG hε)

/-- For an injective encoding `sampleCode G`, `G` is `ε`-biased iff `sampleLinearCode G` is
`ε`-balanced (unconditionally in `ε`). -/
theorem isSmallBias_iff_isEpsBalancedCode_of_injective [Fintype σ] [Nonempty σ] [Fintype ι]
    [DecidableEq ι] {G : σ → ι → Bool} (hinj : Function.Injective (sampleCode G)) (ε : ℝ) :
    IsSmallBias ε ((PMF.uniformOfFintype σ).map G) ↔
      IsEpsBalancedCode (sampleLinearCode G) ε := by
  rw [isSmallBias_map_iff_hammingDist_sampleCode, isEpsBalancedCode_iff]
  constructor
  · intro h c hc hc0
    obtain ⟨v, rfl⟩ := mem_sampleLinearCode.mp hc
    have hv0 : v ≠ 0 := fun hv => hc0 (by simp only [hv, map_zero])
    have hdist := h v 0 hv0
    simpa only [map_zero, hammingDist_zero_right, hammingNorm_toZModSpace] using hdist
  · intro h u v huv
    have hne : u + v ≠ 0 := fun h0 => huv <| by
      funext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      cases hu : u i <;> cases hv : v i <;> simp only [hu, hv] at hi <;>
        first | rfl | exact absurd hi (by decide)
    have hc0 : toZModSpace σ (sampleCode G (u + v)) ≠ 0 := fun h0 =>
      hne (hinj ((toZModSpace σ).injective (by simpa only [map_zero] using h0)))
    have hbal := h _ (mem_sampleLinearCode.mpr ⟨u + v, rfl⟩) hc0
    have hwt : hammingNorm (toZModSpace σ (sampleCode G (u + v))) =
        hammingDist (sampleCode G u) (sampleCode G v) := by
      rw [hammingNorm_toZModSpace, map_add, hammingDist_eq_hammingNorm,
        show -sampleCode G u + sampleCode G v = sampleCode G u + sampleCode G v by
          funext s
          cases sampleCode G u s <;> rfl]
    rwa [hwt] at hbal

/-- **Exact equivalence between `ε`-biased sample spaces and full-dimension `ε`-balanced binary
linear codes** [Ta-Shma, Section 1, p. 2 and Section 2.1, p. 10][TaShma2017]: for `ε < 1`, `G` is
`ε`-biased iff `sampleLinearCode G` has dimension `|ι|` and is `ε`-balanced. -/
theorem isSmallBias_iff_isEpsBalancedCode [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]
    (G : σ → ι → Bool) {ε : ℝ} (hε : ε < 1) :
    IsSmallBias ε ((PMF.uniformOfFintype σ).map G) ↔
      Module.finrank (ZMod 2) (sampleLinearCode G) = Fintype.card ι ∧
        IsEpsBalancedCode (sampleLinearCode G) ε := by
  constructor
  · intro hG
    have hinj := injective_sampleCode_of_isSmallBias hG hε
    exact ⟨(finrank_sampleLinearCode_eq_iff_injective G).mpr hinj,
      (isSmallBias_iff_isEpsBalancedCode_of_injective hinj ε).mp hG⟩
  · rintro ⟨hdim, hbal⟩
    have hinj := (finrank_sampleLinearCode_eq_iff_injective G).mp hdim
    exact (isSmallBias_iff_isEpsBalancedCode_of_injective hinj ε).mpr hbal

/-- Every `ε`-biased sample space `G` produces an `ε`-balanced code `sampleLinearCode G`
(unconditionally in `ε`). -/
theorem isEpsBalancedCode_sampleLinearCode [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]
    {G : σ → ι → Bool} {ε : ℝ} (hG : IsSmallBias ε ((PMF.uniformOfFintype σ).map G)) :
    IsEpsBalancedCode (sampleLinearCode G) ε := by
  intro c hc hc0
  obtain ⟨v, rfl⟩ := mem_sampleLinearCode.mp hc
  have hv0 : v ≠ 0 := fun hv => hc0 (by simp only [hv, map_zero])
  have hdist := ((isSmallBias_map_iff_hammingDist_sampleCode G).mp hG) v 0 hv0
  simpa only [map_zero, hammingDist_zero_right, hammingNorm_toZModSpace] using hdist

/-- Exact information rate `|ι| / |σ|` of `sampleLinearCode G` for any `ε`-biased sample space with
`ε < 1`. -/
theorem rate_sampleLinearCode_eq [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]
    {G : σ → ι → Bool} {ε : ℝ} (hG : IsSmallBias ε ((PMF.uniformOfFintype σ).map G))
    (hε : ε < 1) :
    Cslib.Code.rate (sampleLinearCode G : Set (σ → ZMod 2)) =
      (Fintype.card ι : ℝ) / Fintype.card σ := by
  rw [rate_linearCode_eq_finrank_div_card Fintype.card_pos, finrank_sampleLinearCode_eq hG hε]

/-- Minimum-distance bound `⌈(1 - ε) |σ| / 2⌉₊ ≤ minDist (sampleLinearCode G)` for every
`ε`-biased sample space `G`. -/
theorem le_minDist_sampleLinearCode [Fintype σ] [Nonempty σ] [Fintype ι] [DecidableEq ι]
    {G : σ → ι → Bool} {ε : ℝ} (hG : IsSmallBias ε ((PMF.uniformOfFintype σ).map G)) :
    (⌈(1 - ε) * Fintype.card σ / 2⌉₊ : ℕ∞) ≤
      Cslib.Code.minDist (sampleLinearCode G : Set (σ → ZMod 2)) :=
  (isEpsBalancedCode_sampleLinearCode hG).le_minDist

/-- **Converse code-to-sample-space bridge**: every `k`-dimensional `ε`-balanced binary linear code
`C : Submodule (ZMod 2) (σ → ZMod 2)` arises as `sampleLinearCode G` for an `ε`-biased sample space
`G : σ → BitString k`. -/
theorem exists_sampleSpace_of_isEpsBalancedCode [Fintype σ] [Nonempty σ]
    {C : Submodule (ZMod 2) (σ → ZMod 2)} {k : ℕ} {ε : ℝ}
    (hk : Module.finrank (ZMod 2) C = k) (hC : IsEpsBalancedCode C ε) :
    ∃ G : σ → BitString k,
      sampleLinearCode G = C ∧
        IsSmallBias ε ((PMF.uniformOfFintype σ).map G) := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) C hk
  let G : σ → BitString k := fun s i => bitEquiv ((b i : σ → ZMod 2) s)
  have hcode : sampleLinearCode G = C := by
    ext c
    rw [mem_sampleLinearCode_iff_dotProduct]
    constructor
    · rintro ⟨m, rfl⟩
      have hlin : (fun s => m ⬝ᵥ toZModSpace (Fin k) (G s)) =
          ∑ i : Fin k, m i • (b i : σ → ZMod 2) := by
        funext s
        simp only [dotProduct, toZModSpace_apply, G, bitEquiv.symm_apply_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]
      exact C.sum_mem fun i _ => C.smul_mem (m i) (b i).property
    · intro hc
      refine ⟨b.repr ⟨c, hc⟩, ?_⟩
      funext s
      have hsum := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) s
      simpa only [dotProduct, toZModSpace_apply, G, bitEquiv.symm_apply_apply,
        Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hsum
  have hdim : Module.finrank (ZMod 2) (sampleLinearCode G) = Fintype.card (Fin k) := by
    rw [hcode, hk, Fintype.card_fin]
  have hinj := (finrank_sampleLinearCode_eq_iff_injective G).mp hdim
  exact ⟨G, hcode, (isSmallBias_iff_isEpsBalancedCode_of_injective hinj ε).mpr (hcode.symm ▸ hC)⟩

end SampleLinearCodeBridge

section TaShmaBalancedCodes

/-- **Fixed-`α` Ta-Shma `ε`-balanced binary linear code** (mathematical construction for
[Ta-Shma, Theorem 1, pp. 2 and 8][TaShma2017]): a `noncomputable` `(ZMod 2)`-linear code of block
length `taShmaFixedAlphaSize k ε α` induced by `taShmaFixedAlpha k ε α`. Polynomial-time
constructibility is not certified here. -/
noncomputable def taShmaFixedAlphaCode (k : ℕ) (ε α : ℝ) :
    Submodule (ZMod 2) (Fin (taShmaFixedAlphaSize k ε α) → ZMod 2) :=
  sampleLinearCode (taShmaFixedAlpha k ε α)

/-- Unfolding formula for `taShmaFixedAlphaCode`. -/
@[simp, scoped grind =]
theorem taShmaFixedAlphaCode_eq (k : ℕ) (ε α : ℝ) :
    taShmaFixedAlphaCode k ε α = sampleLinearCode (taShmaFixedAlpha k ε α) := by
  rfl

/-- `taShmaFixedAlphaCode k ε α` is `ε`-balanced for every `k : ℕ`, `0 < ε`, and `α : ℝ`. -/
theorem isEpsBalancedCode_taShmaFixedAlphaCode (k : ℕ) {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    IsEpsBalancedCode (taShmaFixedAlphaCode k ε α) ε :=
  isEpsBalancedCode_sampleLinearCode (isSmallBias_taShmaFixedAlpha k hε α)

/-- `taShmaFixedAlphaCode k ε α` has exact dimension `k` for every `0 < ε < 1`. -/
theorem finrank_taShmaFixedAlphaCode (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (α : ℝ) :
    Module.finrank (ZMod 2) (taShmaFixedAlphaCode k ε α) = k := by
  rw [taShmaFixedAlphaCode_eq]
  simpa only [Fintype.card_fin] using
    finrank_sampleLinearCode_eq (isSmallBias_taShmaFixedAlpha k hε α) hε1

/-- `taShmaFixedAlphaCode k ε α` has minimum distance at least `⌈(1 - ε) * N / 2⌉₊`. -/
theorem le_minDist_taShmaFixedAlphaCode (k : ℕ) {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    (⌈(1 - ε) * taShmaFixedAlphaSize k ε α / 2⌉₊ : ℕ∞) ≤
      Cslib.Code.minDist
        (taShmaFixedAlphaCode k ε α : Set (Fin (taShmaFixedAlphaSize k ε α) → ZMod 2)) := by
  rw [taShmaFixedAlphaCode_eq]
  simpa only [Fintype.card_fin] using
    le_minDist_sampleLinearCode (isSmallBias_taShmaFixedAlpha k hε α)

/-- **Rate bound for Ta-Shma Theorem 1 binary linear codes**: for every `k ≥ 1`, `0 < ε < 1`, and
`α > 0`, `taShmaFixedAlphaCode k ε α` achieves rate at least
`(taShmaFixedAlphaConst α)⁻¹ * ε ^ (2 + α)` (polynomial-time constructibility is not certified
here). -/
theorem rate_taShmaFixedAlphaCode_ge {k : ℕ} (hk : 1 ≤ k) {ε α : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) :
    (taShmaFixedAlphaConst α)⁻¹ * ε ^ (2 + α) ≤
      Cslib.Code.rate
        (taShmaFixedAlphaCode k ε α : Set (Fin (taShmaFixedAlphaSize k ε α) → ZMod 2)) := by
  rw [taShmaFixedAlphaCode_eq,
    rate_sampleLinearCode_eq (isSmallBias_taShmaFixedAlpha k hε α) hε1,
    Fintype.card_fin, Fintype.card_fin]
  have hN : (0 : ℝ) < taShmaFixedAlphaSize k ε α :=
    Nat.cast_pos.mpr (taShmaFixedAlphaSize_pos k ε α)
  have hC : 0 < taShmaFixedAlphaConst α := taShmaFixedAlphaConst_pos α
  have hpow : 0 < ε ^ (2 + α) := Real.rpow_pos_of_pos hε (2 + α)
  have hle := taShmaFixedAlphaSize_le hk hε hε1.le hα
  rw [le_div_iff₀ hN]
  have hmul : (taShmaFixedAlphaConst α)⁻¹ * ε ^ (2 + α) * (taShmaFixedAlphaSize k ε α : ℝ) ≤
      (taShmaFixedAlphaConst α)⁻¹ * ε ^ (2 + α) *
        (taShmaFixedAlphaConst α * k / ε ^ (2 + α)) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  refine hmul.trans_eq ?_
  field_simp [hC.ne', hpow.ne']

/-- **Near-optimal Ta-Shma `ε`-balanced binary linear code** (mathematical construction for
[Ta-Shma, Theorem 2, pp. 2 and 8][TaShma2017]): a `noncomputable` `(ZMod 2)`-linear code of block
length `taShmaNearOptimalSize k L` induced by `taShmaNearOptimal k L`. Polynomial-time
constructibility is not certified here. -/
noncomputable def taShmaBalancedCode (k L : ℕ) :
    Submodule (ZMod 2) (Fin (taShmaNearOptimalSize k L) → ZMod 2) :=
  sampleLinearCode (taShmaNearOptimal k L)

/-- Unfolding formula for `taShmaBalancedCode`. -/
@[simp, scoped grind =]
theorem taShmaBalancedCode_eq (k L : ℕ) :
    taShmaBalancedCode k L = sampleLinearCode (taShmaNearOptimal k L) := by
  rfl

/-- `taShmaBalancedCode k L` is `((1 / 2) ^ L)`-balanced for all `k, L : ℕ`. -/
theorem isEpsBalancedCode_taShmaBalancedCode (k L : ℕ) :
    IsEpsBalancedCode (taShmaBalancedCode k L) ((1 / 2 : ℝ) ^ L) :=
  isEpsBalancedCode_sampleLinearCode (isSmallBias_taShmaNearOptimal k L)

/-- `taShmaBalancedCode k (expanderWalkPrecision ε)` is `ε`-balanced for every `0 < ε`. -/
theorem isEpsBalancedCode_taShmaBalancedCode_precision (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsEpsBalancedCode (taShmaBalancedCode k (expanderWalkPrecision ε)) ε :=
  isEpsBalancedCode_sampleLinearCode (isSmallBias_taShmaNearOptimal_precision k hε)

/-- `taShmaBalancedCode k (expanderWalkPrecision ε)` has exact dimension `k` for every `0 < ε < 1`.
-/
theorem finrank_taShmaBalancedCode_precision (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Module.finrank (ZMod 2) (taShmaBalancedCode k (expanderWalkPrecision ε)) = k := by
  rw [taShmaBalancedCode_eq]
  simpa only [Fintype.card_fin] using
    finrank_sampleLinearCode_eq (isSmallBias_taShmaNearOptimal_precision k hε) hε1

/-- `taShmaBalancedCode k (expanderWalkPrecision ε)` has minimum distance at least
`⌈(1 - ε) * N / 2⌉₊`. -/
theorem le_minDist_taShmaBalancedCode_precision (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (⌈(1 - ε) * taShmaNearOptimalSize k (expanderWalkPrecision ε) / 2⌉₊ : ℕ∞) ≤
      Cslib.Code.minDist
        (taShmaBalancedCode k (expanderWalkPrecision ε) :
          Set (Fin (taShmaNearOptimalSize k (expanderWalkPrecision ε)) → ZMod 2)) := by
  rw [taShmaBalancedCode_eq]
  simpa only [Fintype.card_fin] using
    le_minDist_sampleLinearCode (isSmallBias_taShmaNearOptimal_precision k hε)

/-- **Near-GV rate bound for Ta-Shma Theorem 2 binary linear codes**
[Ta-Shma, Theorem 2, pp. 2 and 8][TaShma2017]: for every `k ≥ 1` and `0 < ε < 1`,
`taShmaBalancedCode k (expanderWalkPrecision ε)` achieves rate at least
`2 ^ (-taShmaNearOptimalConstExp) * ε ^ 2 * 2 ^ (-taShmaNearOptimalOverheadConst *
(log₂(1 / ε)) ^ (2 / 3) * (log₂(max 2 (log₂(1 / ε)))) ^ (1 / 3))`, matching the Gilbert-Varshamov
rate `Θ(ε ^ 2)` (`gvRate_near_half`) up to the subpolynomial factor
`2 ^ (-O((log₂(1 / ε)) ^ (2 / 3) * (log₂ log₂(1 / ε)) ^ (1 / 3)))` (polynomial-time
constructibility is not certified here). -/
theorem rate_taShmaBalancedCode_precision_ge {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    (2 : ℝ) ^ (-(taShmaNearOptimalConstExp : ℝ)) * ε ^ 2 *
        (2 : ℝ) ^ (-((taShmaNearOptimalOverheadConst : ℝ) *
          (Real.logb 2 (1 / ε)) ^ ((2 : ℝ) / 3) *
          (Real.logb 2 (max 2 (Real.logb 2 (1 / ε)))) ^ ((1 : ℝ) / 3))) ≤
      Cslib.Code.rate
        (taShmaBalancedCode k (expanderWalkPrecision ε) :
          Set (Fin (taShmaNearOptimalSize k (expanderWalkPrecision ε)) → ZMod 2)) := by
  rw [taShmaBalancedCode_eq,
    rate_sampleLinearCode_eq (isSmallBias_taShmaNearOptimal_precision k hε) hε1,
    Fintype.card_fin, Fintype.card_fin]
  set E : ℝ := (taShmaNearOptimalOverheadConst : ℝ) *
      (Real.logb 2 (1 / ε)) ^ ((2 : ℝ) / 3) *
      (Real.logb 2 (max 2 (Real.logb 2 (1 / ε)))) ^ ((1 : ℝ) / 3)
  have hN : (0 : ℝ) < taShmaNearOptimalSize k (expanderWalkPrecision ε) :=
    Nat.cast_pos.mpr (taShmaNearOptimalSize_pos k _)
  have h2log : (2 : ℝ) ^ (2 * Real.logb 2 (1 / ε)) = (1 / ε) ^ 2 := by
    rw [mul_comm, Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos one_lt_two.ne' (one_div_pos.mpr hε), Real.rpow_two]
  have hle := taShmaNearOptimalSize_precision_le hk hε hε1.le
  rw [Real.rpow_add two_pos, h2log] at hle
  rw [le_div_iff₀ hN]
  have hmul :
      (2 : ℝ) ^ (-(taShmaNearOptimalConstExp : ℝ)) * ε ^ 2 * (2 : ℝ) ^ (-E) *
          (taShmaNearOptimalSize k (expanderWalkPrecision ε) : ℝ) ≤
        (2 : ℝ) ^ (-(taShmaNearOptimalConstExp : ℝ)) * ε ^ 2 * (2 : ℝ) ^ (-E) *
          ((2 : ℝ) ^ taShmaNearOptimalConstExp * k * ((1 / ε) ^ 2 * (2 : ℝ) ^ E)) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  refine hmul.trans_eq ?_
  rw [Real.rpow_neg two_pos.le, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div_pow]
  field_simp [hε.ne', (Real.rpow_pos_of_pos two_pos E).ne']

end TaShmaBalancedCodes

section Witnesses

/-- Boundary witness demonstrating that full dimension (`finrank = k`) is necessary in
`isSmallBias_iff_isEpsBalancedCode`: the constant-zero sample space on `Unit → BitString 1` yields
the zero code `⊥`, which is vacuously `(1 / 2)`-balanced yet not `(1 / 2)`-biased. -/
private example :
    IsEpsBalancedCode (sampleLinearCode fun _ : Unit => (0 : BitString 1)) (1 / 2) ∧
    ¬ IsSmallBias (1 / 2 : ℝ)
      ((PMF.uniformOfFintype Unit).map fun _ : Unit => (0 : BitString 1)) := by
  refine ⟨fun c hc hc0 => ?_, fun h => ?_⟩
  · obtain ⟨v, rfl⟩ := mem_sampleLinearCode.mp hc
    exfalso
    refine hc0 ?_
    ext s
    simp only [toZModSpace_apply, sampleCode_apply, Pi.zero_apply, dotProduct_zero, map_zero]
  · have hb := h ({0} : Finset (Fin 1)) (singleton_nonempty 0)
    rw [bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card] at hb
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one,
      div_one, chi_zero, abs_one] at hb
    norm_num at hb

/-- Non-vacuity witness exercising `isEpsBalancedCode_taShmaFixedAlphaCode`,
`finrank_taShmaFixedAlphaCode`, `le_minDist_taShmaFixedAlphaCode`, `rate_taShmaFixedAlphaCode_ge`,
`isEpsBalancedCode_taShmaBalancedCode_precision`, `finrank_taShmaBalancedCode_precision`,
`le_minDist_taShmaBalancedCode_precision`, `rate_taShmaBalancedCode_precision_ge`,
`gvRate_near_half`, and `exists_gvLinearCode_near_half` at `k = 1`, `n = 1`, `ε = 1 / 2`, `α = 1`.
-/
private example :
    IsEpsBalancedCode (taShmaFixedAlphaCode 1 (1 / 2) 1) (1 / 2) ∧
    Module.finrank (ZMod 2) (taShmaFixedAlphaCode 1 (1 / 2) 1) = 1 ∧
    (⌈(1 - (1 / 2 : ℝ)) * taShmaFixedAlphaSize 1 (1 / 2) 1 / 2⌉₊ : ℕ∞) ≤
      Cslib.Code.minDist
        (taShmaFixedAlphaCode 1 (1 / 2) 1 :
          Set (Fin (taShmaFixedAlphaSize 1 (1 / 2) 1) → ZMod 2)) ∧
    (taShmaFixedAlphaConst 1)⁻¹ * (1 / 2 : ℝ) ^ (2 + (1 : ℝ)) ≤
      Cslib.Code.rate
        (taShmaFixedAlphaCode 1 (1 / 2) 1 :
          Set (Fin (taShmaFixedAlphaSize 1 (1 / 2) 1) → ZMod 2)) ∧
    IsEpsBalancedCode (taShmaBalancedCode 1 (expanderWalkPrecision (1 / 2))) (1 / 2) ∧
    Module.finrank (ZMod 2) (taShmaBalancedCode 1 (expanderWalkPrecision (1 / 2))) = 1 ∧
    (⌈(1 - (1 / 2 : ℝ)) * taShmaNearOptimalSize 1 (expanderWalkPrecision (1 / 2)) / 2⌉₊ : ℕ∞) ≤
      Cslib.Code.minDist
        (taShmaBalancedCode 1 (expanderWalkPrecision (1 / 2)) :
          Set (Fin (taShmaNearOptimalSize 1 (expanderWalkPrecision (1 / 2))) → ZMod 2)) ∧
    (2 : ℝ) ^ (-(taShmaNearOptimalConstExp : ℝ)) * (1 / 2 : ℝ) ^ 2 *
        (2 : ℝ) ^ (-((taShmaNearOptimalOverheadConst : ℝ) *
          (Real.logb 2 (1 / (1 / 2 : ℝ))) ^ ((2 : ℝ) / 3) *
          (Real.logb 2 (max 2 (Real.logb 2 (1 / (1 / 2 : ℝ))))) ^ ((1 : ℝ) / 3))) ≤
      Cslib.Code.rate
        (taShmaBalancedCode 1 (expanderWalkPrecision (1 / 2)) :
          Set (Fin (taShmaNearOptimalSize 1 (expanderWalkPrecision (1 / 2))) → ZMod 2)) ∧
    ((1 / 2 : ℝ) ^ 2 / (2 * Real.log 2) ≤
        1 - Real.qaryEntropy 2 ((1 - (1 / 2 : ℝ)) / 2) / Real.log 2 ∧
      1 - Real.qaryEntropy 2 ((1 - (1 / 2 : ℝ)) / 2) / Real.log 2 ≤
        (1 / 2 : ℝ) ^ 2 / Real.log 2) ∧
    ∃ C : Submodule (ZMod 2) (Fin 1 → ZMod 2),
      Module.finrank (ZMod 2) C = 1 ∧
        (⌊(1 - (1 / 2 : ℝ)) / 2 * 1⌋₊ : ℕ∞) <
          Cslib.Code.minDist (C : Set (Fin 1 → ZMod 2)) := by
  refine ⟨isEpsBalancedCode_taShmaFixedAlphaCode 1 (by norm_num) 1,
    finrank_taShmaFixedAlphaCode 1 (by norm_num) (by norm_num) 1,
    le_minDist_taShmaFixedAlphaCode 1 (by norm_num) 1,
    rate_taShmaFixedAlphaCode_ge le_rfl (by norm_num) (by norm_num) one_pos,
    isEpsBalancedCode_taShmaBalancedCode_precision 1 (by norm_num),
    finrank_taShmaBalancedCode_precision 1 (by norm_num) (by norm_num),
    le_minDist_taShmaBalancedCode_precision 1 (by norm_num),
    rate_taShmaBalancedCode_precision_ge le_rfl (by norm_num) (by norm_num),
    gvRate_near_half (by norm_num) (by norm_num), ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 / (2 * Real.log 2) := by positivity
  have hlt : ((1 : ℕ) : ℝ) < (1 : ℕ) * ((1 / 2 : ℝ) ^ 2 / (2 * Real.log 2)) + 1 := by
    push_cast
    linarith
  simpa only [Nat.cast_one] using
    exists_gvLinearCode_near_half 1 1 (ε := 1 / 2) (by norm_num) (by norm_num) hlt

end Witnesses

end Cslib.BitString
