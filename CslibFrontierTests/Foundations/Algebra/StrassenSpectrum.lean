/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Algebra.StrassenSpectrum

/-!
# Tests for Strassen Semirings, Asymptotic Spectra, and Spectral Interpolation

Concrete non-vacuity and automation witnesses for
`CslibFrontier.Foundations.Algebra.StrassenSpectrum`:

* `NNReal` with `A = {x : NNReal | x ≠ 0}`: proves `StrassenSemiring NNReal`, `IsADecomposable`,
  uniqueness of its spectral point, `HasACoverProperty`, Lemmas 2.5–2.6, all six parts of
  Theorem 2.4, Lemma 2.9, all six parts of Theorem 2.10, Corollaries 2.11–2.13, and path
  log-convexity (`log_spectralInterp_convexOn`, `spectralInterp_le_geomAvg`,
  `spectralInterp_le_max`).
* `GeOneNNReal` (`{0} ∪ [1, ∞) ⊆ NNReal`): satisfies `∀ s ≠ 0, 1 ≤ s` and instantiates Section 2.5
  (`subrank`, `rank`, `asymptoticSubrank`, `asymptoticRank`, Fekete limits `tendsto_rank_rpow` and
  `tendsto_subrank_rpow`, `IsGapped`) and Corollary 2.14
  (`evalImage_eq_Icc_asymptoticSubrank_asymptoticRank_of_duality`) non-vacuously on `3/2`.
* `PairSemiring` (`{0} ∪ ([1, ∞) × [1, ∞)) ⊆ NNReal × NNReal`): exhibits two distinct spectral
  points `proj₁SpectralPoint ≠ proj₂SpectralPoint` (non-singleton `SpectralPoint`), exercises
  `CompactSpace` and `T2Space`, and verifies a strict gap `Q~(1, 2) = 1 < 2 = R~(1, 2)`.
* Automation checks exercising every exported `@[simp, scoped grind =]` and `scoped grind_pattern`
  declaration under `open scoped Cslib.Algebra.StrassenSpectrum`.
-/

public section

noncomputable section

open Filter Set Topology Cslib.Algebra.StrassenSpectrum
open scoped BigOperators unitInterval Cslib.Algebra.StrassenSpectrum

namespace Cslib.Tests.StrassenSpectrum

/-! ### Witness 1: `NNReal` with `A = {x : NNReal | x ≠ 0}` -/

/-- `NNReal` is a Strassen semiring under its standard operations and order. -/
instance instStrassenSemiringNNReal : StrassenSemiring NNReal where
  zero_le _ := bot_le
  add_le_add_left h u := add_le_add h (le_refl u)
  mul_le_mul_of_nonneg_left h u := mul_le_mul_of_nonneg_left h bot_le
  natCast_le_natCast_iff := Nat.cast_le
  archimedean {s} hs t := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
    obtain ⟨m, hm⟩ := exists_nat_gt ((t : ℝ) / (s : ℝ))
    refine ⟨m, ?_⟩
    have hle : (t : ℝ) ≤ (m : ℝ) * (s : ℝ) := ((div_lt_iff₀ hs_pos).mp hm).le
    exact_mod_cast hle

/-- The identity spectral point on `NNReal`. -/
@[expose] def idSpectralPointNNReal : SpectralPoint NNReal where
  toFun x := (x : ℝ)
  nonneg' x := NNReal.coe_nonneg x
  map_zero' := NNReal.coe_zero
  map_one' := NNReal.coe_one
  map_add' x y := NNReal.coe_add x y
  map_mul' x y := NNReal.coe_mul x y
  monotone' h := NNReal.coe_le_coe.mpr h

/-- Every spectral point on `NNReal` coincides with the identity coercion `NNReal → ℝ`. -/
theorem eq_idSpectralPointNNReal (f : SpectralPoint NNReal) : f = idSpectralPointNNReal := by
  ext x
  change f x = (x : ℝ)
  have hclose : ∀ n : ℕ, 1 ≤ n → |f x - (x : ℝ)| ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set p : ℕ := Nat.floor ((n : ℝ) * (x : ℝ))
    have hp_le : (p : ℝ) ≤ (n : ℝ) * (x : ℝ) := Nat.floor_le (by positivity)
    have hlt_p1 : (n : ℝ) * (x : ℝ) < ((p + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((n : ℝ) * (x : ℝ))
    have hp_nn : (p : NNReal) ≤ (n : NNReal) * x := by exact_mod_cast hp_le
    have hnx_nn : (n : NNReal) * x ≤ ((p + 1 : ℕ) : NNReal) := by exact_mod_cast hlt_p1.le
    have hf_lo : (p : ℝ) ≤ (n : ℝ) * f x := by
      simpa only [f.map_natCast, f.map_mul] using f.monotone hp_nn
    have hf_hi : (n : ℝ) * f x ≤ (p : ℝ) + 1 := by
      have h1 := f.monotone hnx_nn
      rw [f.map_mul, f.map_natCast, f.map_natCast, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hx_hi : (n : ℝ) * (x : ℝ) ≤ (p : ℝ) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hlt_p1.le
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← mul_le_mul_iff_right₀ hn_pos]
      have hmul : (n : ℝ) * ((n : ℝ)⁻¹ + f x) = 1 + (n : ℝ) * f x := by
        rw [mul_add, mul_inv_cancel₀ hn_pos.ne']
      linarith
    · rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hn_pos]
      have hmul : (n : ℝ) * ((n : ℝ)⁻¹ + (x : ℝ)) = 1 + (n : ℝ) * (x : ℝ) := by
        rw [mul_add, mul_inv_cancel₀ hn_pos.ne']
      linarith
  by_contra hne
  have hpos : 0 < |f x - (x : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (|f x - (x : ℝ)|)⁻¹
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn
    exact not_lt.mpr (inv_nonneg.mpr hpos.le) hn
  have h1 := hclose n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h2 : (n : ℝ)⁻¹ < |f x - (x : ℝ)| := (inv_lt_comm₀ hn_pos hpos).mpr hn
  linarith

/-- The set of nonzero elements of `NNReal`. -/
@[expose] def nnrealPosSet : Set NNReal := {x : NNReal | x ≠ 0}

/-- `NNReal` is `nnrealPosSet`-decomposable. -/
theorem isADecomposable_nnreal : IsADecomposable nnrealPosSet := by
  refine IsADecomposable.of_tendsto (fun _ ha => ha)
    (fun a ha b hb => mul_ne_zero ha hb)
    (fun m hm => Nat.cast_ne_zero.mpr (by omega))
    (fun s hs => ⟨s, hs, le_refl s⟩)
    (fun s hs => ?_)
  have hconst : ∀ n : ℕ, ((aLength nnrealPosSet (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹ = 1 := by
    intro n
    have hpow : s ^ n ∈ nnrealPosSet := pow_ne_zero n hs
    rw [aLength_eq_one_of_mem (fun _ ha => ha) hpow]
    simp only [ENat.toNat_one, Nat.cast_one, Real.one_rpow]
  simp_rw [hconst]
  exact tendsto_const_nhds

/-- Every tuple of spectral points on `NNReal` has the `nnrealPosSet`-cover property. -/
theorem hasACoverProperty_nnreal {r : ℕ} (g : Fin r → SpectralPoint NNReal) :
    HasACoverProperty nnrealPosSet g := by
  have hg : g = fun _ => idSpectralPointNNReal := funext fun i => eq_idSpectralPointNNReal (g i)
  rw [hg]
  exact hasACoverProperty_const (fun _ ha => ha) idSpectralPointNNReal

/-- Non-vacuity witness for Theorem 2.4, Lemma 2.6, Lemma 2.9, Theorem 2.10, Corollaries 2.11–2.13,
and path log-convexity on `NNReal`. -/
theorem witness_nnreal_engine :
    CompactSpace (SpectralPoint NNReal) ∧
    T2Space (SpectralPoint NNReal) ∧
    ContractibleSpace (SpectralPoint NNReal) ∧
    PathConnectedSpace (SpectralPoint NNReal) ∧
    IsPathConnected (evalTuple ![(2 : NNReal), (3 : NNReal)]) ∧
    evalImage (2 : NNReal) = Set.Icc (sInf (evalImage (2 : NNReal)))
      (sSup (evalImage (2 : NNReal))) ∧
    IsCompact (Set.range (restrictA nnrealPosSet (S := NNReal))) ∧
    Convex ℝ (Set.range fun f : SpectralPoint NNReal =>
      fun a : nnrealPosSet => Real.log (f a.val)) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t =>
      Real.log (spectralInterpVal nnrealPosSet idSpectralPointNNReal idSpectralPointNNReal t 2)) :=
  let hcov1 : ∀ f₀ : SpectralPoint NNReal,
      HasACoverProperty nnrealPosSet ![f₀, idSpectralPointNNReal] :=
    fun f₀ => hasACoverProperty_nnreal ![f₀, idSpectralPointNNReal]
  let hcov2 : ∀ f₀ f₁ : SpectralPoint NNReal, HasACoverProperty nnrealPosSet ![f₀, f₁] :=
    fun f₀ f₁ => hasACoverProperty_nnreal ![f₀, f₁]
  ⟨inferInstance, inferInstance,
    contractibleSpace_spectralPoint isADecomposable_nnreal idSpectralPointNNReal hcov1,
    pathConnectedSpace_spectralPoint isADecomposable_nnreal idSpectralPointNNReal hcov1,
    isPathConnected_evalTuple isADecomposable_nnreal idSpectralPointNNReal hcov1 ![2, 3],
    evalImage_eq_Icc isADecomposable_nnreal idSpectralPointNNReal hcov1 2,
    isCompact_range_restrictA nnrealPosSet,
    convex_log_evalA isADecomposable_nnreal hcov2,
    log_spectralInterp_convexOn isADecomposable_nnreal (hcov2 _ _) (by norm_num)⟩

/-- Direct witness for Lemma 2.9, Theorem 2.4(vi), Theorem 2.10(iv)–(vi), and the restriction
homeomorphism `restrictAHomeomorph` on `NNReal`. -/
theorem witness_nnreal_theorems :
    let hcov := hasACoverProperty_nnreal ![idSpectralPointNNReal, idSpectralPointNNReal]
    let hw := isAGood_geomAvg_of_hasACoverProperty (fun _ ha => ha) hcov
      (isProbSimplex_pair (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩)
    spectralPointOfAGood isADecomposable_nnreal hw = idSpectralPointNNReal ∧
    spectralInterp isADecomposable_nnreal hcov
      (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ (2 : NNReal) = 2 ∧
    Continuous (fun t : I => spectralInterp isADecomposable_nnreal hcov t.property) ∧
    Continuous (fun p : SpectralPoint NNReal × I =>
      spectralInterp isADecomposable_nnreal (hasACoverProperty_nnreal ![p.1, idSpectralPointNNReal])
        p.2.property) ∧
    Nonempty (SpectralPoint NNReal ≃ₜ Set.range (restrictA nnrealPosSet (S := NNReal))) := by
  dsimp only
  let hcov := hasACoverProperty_nnreal ![idSpectralPointNNReal, idSpectralPointNNReal]
  let ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let hw := isAGood_geomAvg_of_hasACoverProperty (fun _ ha => ha) hcov (isProbSimplex_pair ht)
  refine ⟨?_, ?_, continuous_spectralInterp isADecomposable_nnreal hcov,
    continuous_spectralInterp_joint isADecomposable_nnreal idSpectralPointNNReal
      (fun f₀ => hasACoverProperty_nnreal ![f₀, idSpectralPointNNReal]),
    ⟨restrictAHomeomorph isADecomposable_nnreal⟩⟩
  · refine (spectralPointOfAGood_unique isADecomposable_nnreal hw fun a ha => ?_).symm
    rw [← pairWeight_eq_geomAvg, pairWeight,
      ← Real.rpow_add (idSpectralPointNNReal.pos_of_ne_zero ha), sub_add_cancel, Real.rpow_one]
  · have h2 : idSpectralPointNNReal (2 : NNReal) = 2 := by
      change ((2 : NNReal) : ℝ) = 2
      norm_num
    rw [spectralInterp_on_A isADecomposable_nnreal hcov ht (by norm_num : (2 : NNReal) ≠ 0), h2,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_one]

/-- Direct concrete instantiations of Equation (2), all ten parts of Lemma 2.5, all three parts of
Lemma 2.6, and Theorem 2.4(ii)–(v) on `NNReal`. -/
theorem witness_nnreal_decomposable_lemmas :
    let w : NNReal → ℝ := idSpectralPointNNReal
    let hw := idSpectralPointNNReal.isAGood nnrealPosSet
    let F := spectralPointOfAGood isADecomposable_nnreal hw
    Tendsto (fun n : ℕ => ((aLength nnrealPosSet ((2 : NNReal) ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 1) ∧
    0 ≤ wSubrank nnrealPosSet w 2 ∧
    wSubrank nnrealPosSet w 2 ≤ wRank nnrealPosSet w 2 ∧
    wSubrank nnrealPosSet w 2 ≤ wSubrank nnrealPosSet w 3 ∧
    wRank nnrealPosSet w 2 ≤ wRank nnrealPosSet w 3 ∧
    wSubrank nnrealPosSet w 2 = w 2 ∧
    wRank nnrealPosSet w 2 = w 2 ∧
    wSubrank nnrealPosSet w 2 * wSubrank nnrealPosSet w 3 ≤ wSubrank nnrealPosSet w (2 * 3) ∧
    wRank nnrealPosSet w (2 * 3) ≤ wRank nnrealPosSet w 2 * wRank nnrealPosSet w 3 ∧
    wRank nnrealPosSet w (2 + 3) ≤ wRank nnrealPosSet w 2 + wRank nnrealPosSet w 3 ∧
    wRank nnrealPosSet w 2 ≤
      ((aLength nnrealPosSet (2 : NNReal)).toNat : ℝ) * wSubrank nnrealPosSet w 2 ∧
    (0 < wSubrank nnrealPosSet w ((2 : NNReal) ^ 2) ∧
      wSubrank nnrealPosSet w ((2 : NNReal) ^ 2) ≤ spectralVal nnrealPosSet w 2 ^ 2 ∧
      spectralVal nnrealPosSet w 2 ^ 2 ≤ wRank nnrealPosSet w ((2 : NNReal) ^ 2) ∧
      wRank nnrealPosSet w ((2 : NNReal) ^ 2) ≤
        ((aLength nnrealPosSet ((2 : NNReal) ^ 2)).toNat : ℝ) *
          wSubrank nnrealPosSet w ((2 : NNReal) ^ 2)) ∧
    Tendsto (fun n : ℕ => wSubrank nnrealPosSet w ((2 : NNReal) ^ n) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (spectralVal nnrealPosSet w 2)) ∧
    Tendsto (fun n : ℕ => wRank nnrealPosSet w ((2 : NNReal) ^ n) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (spectralVal nnrealPosSet w 2)) ∧
    ((∀ a ∈ ([(2 : NNReal) ^ 2] : List NNReal), w a ≤ F 2 ^ 2) ∧
      F 2 ^ 2 ≤ (([(2 : NNReal) ^ 2] : List NNReal).map w).sum) ∧
    F 2 = w 2 ∧
    idSpectralPointNNReal 2 ≤ F 2 ∧
    F 2 ≤ ((2 : NNReal) : ℝ) := by
  dsimp only
  let hA := isADecomposable_nnreal
  let hw := idSpectralPointNNReal.isAGood nnrealPosSet
  have h2 : (2 : NNReal) ∈ nnrealPosSet := by
    change (2 : NNReal) ≠ 0
    norm_num
  have h2sq : ((2 : NNReal) ^ 2) ∈ nnrealPosSet := by
    change (2 : NNReal) ^ 2 ≠ 0
    norm_num
  have h23 : (2 : NNReal) ≤ 3 := by norm_num
  exact ⟨hA.tendsto_aLength h2,
    wSubrank_nonneg hA.natCast_mem hw 2,
    wSubrank_le_wRank hA.natCast_mem hw 2,
    wSubrank_mono hA.natCast_mem hw h23,
    wRank_mono hA.natCast_mem hw h23,
    wSubrank_eq_of_mem hA.natCast_mem hw h2,
    wRank_eq_of_mem hA.natCast_mem hw h2,
    wSubrank_mul_ge hA.mul_mem hA.natCast_mem hw 2 3,
    wRank_mul_le hA.mul_mem hA.natCast_mem hw 2 3,
    wRank_add_le hA.natCast_mem hw 2 3,
    wRank_le_aLength_mul_wSubrank hA.natCast_mem hw (hA.aLength_lt_top 2),
    spectralVal_sandwich hA hw h2 (n := 2) (by norm_num),
    tendsto_wSubrank_rpow hA hw h2,
    tendsto_wRank_rpow hA hw h2,
    spectralPointOfAGood_decomp_bounds hA hw (isADecomp_singleton h2sq),
    spectralPointOfAGood_eq_of_mem hA hw h2,
    le_spectralPointOfAGood hA hw (fun _ _ => le_refl _) 2,
    spectralPointOfAGood_le hA hw NNReal.coe_nonneg NNReal.coe_mul
      (fun h => NNReal.coe_le_coe.mpr h) (fun _ _ => le_refl _) 2⟩

/-- Direct concrete instantiations of `spectralInterp_zero`, `spectralInterp_one`,
`spectralInterp_le_geomAvg`, `spectralInterp_le_max`, `spectralInterpPath`, `spectralInterpTuple`,
and `evalTuplePath` on `NNReal`. -/
theorem witness_nnreal_interp_paths :
    let hA := isADecomposable_nnreal
    let f := idSpectralPointNNReal
    let hcov := hasACoverProperty_nnreal ![f, f]
    let ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    spectralInterp hA hcov (left_mem_Icc.mpr zero_le_one) = f ∧
    spectralInterp hA hcov (right_mem_Icc.mpr zero_le_one) = f ∧
    spectralInterp hA hcov ht 2 ≤ f 2 ^ (1 - (1 / 2 : ℝ)) * f 2 ^ (1 / 2 : ℝ) ∧
    spectralInterp hA hcov ht 2 ≤ max (f 2) (f 2) ∧
    (spectralInterpPath hA hcov) 0 = f ∧
    (spectralInterpPath hA hcov) 1 = f ∧
    spectralInterpTuple hA hcov (isProbSimplex_pair ht) (2 : NNReal) = 2 ∧
    (evalTuplePath hA hcov ![(2 : NNReal), 3]) 0 0 = 2 ∧
    (evalTuplePath hA hcov ![(2 : NNReal), 3]) 1 1 = 3 := by
  dsimp only
  let hA := isADecomposable_nnreal
  let f := idSpectralPointNNReal
  let hcov := hasACoverProperty_nnreal ![f, f]
  let ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨spectralInterp_zero hA hcov, spectralInterp_one hA hcov,
    spectralInterp_le_geomAvg hA hcov ht 2, spectralInterp_le_max hA hcov ht 2,
    (spectralInterpPath hA hcov).source, (spectralInterpPath hA hcov).target, ?_, ?_, ?_⟩
  · have h2 : f (2 : NNReal) = 2 := by
      change ((2 : NNReal) : ℝ) = 2
      norm_num
    rw [spectralInterpTuple_on_A hA hcov (isProbSimplex_pair ht) (by norm_num : (2 : NNReal) ≠ 0),
      ← pairWeight_eq_geomAvg, pairWeight, h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      sub_add_cancel, Real.rpow_one]
  · have h0 := congrFun (evalTuplePath hA hcov ![(2 : NNReal), 3]).source 0
    have h2 : f (2 : NNReal) = 2 := by
      change ((2 : NNReal) : ℝ) = 2
      norm_num
    simpa only [Matrix.cons_val_zero] using h0.trans h2
  · have h1 := congrFun (evalTuplePath hA hcov ![(2 : NNReal), 3]).target 1
    have h3 : f (3 : NNReal) = 3 := by
      change ((3 : NNReal) : ℝ) = 3
      norm_num
    simpa only [Matrix.cons_val_one] using h1.trans h3

/-! ### Witness 2: `GeOneNNReal := {0} ∪ [1, ∞)` (Section 2.5 and Corollary 2.14) -/

/-- Subsemiring `{0} ∪ [1, ∞)` of `NNReal`, satisfying `∀ s ≠ 0, 1 ≤ s`. -/
@[expose] def geOneSubsemiring : Subsemiring NNReal where
  carrier := {x : NNReal | x = 0 ∨ 1 ≤ x}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (le_refl 1)
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ha1
    · simpa only [zero_add] using hb
    · exact Or.inr (ha1.trans (le_add_right (le_refl a)))
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | ha1
    · left; exact zero_mul b
    · rcases hb with rfl | hb1
      · left; exact mul_zero a
      · right; simpa only [one_mul] using mul_le_mul' ha1 hb1

/-- Type alias for `{0} ∪ [1, ∞) ⊆ NNReal`. -/
abbrev GeOneNNReal := geOneSubsemiring

private theorem geOne_one_le {s : GeOneNNReal} (hs : s ≠ 0) : (1 : GeOneNNReal) ≤ s := by
  rcases s.property with h0 | h1
  · exact absurd (Subtype.ext h0) hs
  · exact h1

/-- `GeOneNNReal` is a Strassen semiring. -/
instance instStrassenSemiringGeOne : StrassenSemiring GeOneNNReal where
  zero_le _ := (bot_le : (0 : NNReal) ≤ _)
  add_le_add_left h u := add_le_add (a := (_ : NNReal)) h (le_refl u.val)
  mul_le_mul_of_nonneg_left h u := mul_le_mul_of_nonneg_left (a := u.val) h bot_le
  natCast_le_natCast_iff {m n} := by
    change (m : NNReal) ≤ (n : NNReal) ↔ m ≤ n
    exact Nat.cast_le
  archimedean {s} hs t := by
    have hs1 : (1 : NNReal) ≤ s.val := geOne_one_le hs
    obtain ⟨m, hm⟩ := exists_nat_ge t.val
    refine ⟨m, ?_⟩
    change t.val ≤ (m : NNReal) * s.val
    exact hm.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 (bot_le : (0 : NNReal) ≤ m))

/-- The identity spectral point on `GeOneNNReal`. -/
@[expose] def idSpectralPointGeOne : SpectralPoint GeOneNNReal where
  toFun x := (x.val : ℝ)
  nonneg' x := NNReal.coe_nonneg x.val
  map_zero' := by simp only [ZeroMemClass.coe_zero, NNReal.coe_zero]
  map_one' := by simp only [OneMemClass.coe_one, NNReal.coe_one]
  map_add' x y := by simp only [AddMemClass.coe_add, NNReal.coe_add]
  map_mul' x y := by simp only [MulMemClass.coe_mul, NNReal.coe_mul]
  monotone' h := NNReal.coe_le_coe.mpr h

/-- Every spectral point on `GeOneNNReal` equals `idSpectralPointGeOne`. -/
theorem eq_idSpectralPointGeOne (f : SpectralPoint GeOneNNReal) : f = idSpectralPointGeOne := by
  ext x
  change f x = (x.val : ℝ)
  by_cases hx0 : x = 0
  · subst hx0; simp only [f.map_zero, ZeroMemClass.coe_zero, NNReal.coe_zero]
  have hclose : ∀ n : ℕ, 1 ≤ n → |f x - (x.val : ℝ)| ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set p : ℕ := Nat.floor ((n : ℝ) * (x.val : ℝ))
    have hp_le : (p : ℝ) ≤ (n : ℝ) * (x.val : ℝ) := Nat.floor_le (by positivity)
    have hlt_p1 : (n : ℝ) * (x.val : ℝ) < ((p + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one ((n : ℝ) * (x.val : ℝ))
    have hp_ge : (p : GeOneNNReal) ≤ (n : GeOneNNReal) * x := by
      change (p : NNReal) ≤ (n : NNReal) * x.val
      exact_mod_cast hp_le
    have hnx_le : (n : GeOneNNReal) * x ≤ ((p + 1 : ℕ) : GeOneNNReal) := by
      change (n : NNReal) * x.val ≤ ((p + 1 : ℕ) : NNReal)
      exact_mod_cast hlt_p1.le
    have hf_lo : (p : ℝ) ≤ (n : ℝ) * f x := by
      simpa only [f.map_natCast, f.map_mul] using f.monotone hp_ge
    have hf_hi : (n : ℝ) * f x ≤ (p : ℝ) + 1 := by
      have h1 := f.monotone hnx_le
      rw [f.map_mul, f.map_natCast, f.map_natCast, Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hx_hi : (n : ℝ) * (x.val : ℝ) ≤ (p : ℝ) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hlt_p1.le
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, ← mul_le_mul_iff_right₀ hn_pos]
      have hmul : (n : ℝ) * ((n : ℝ)⁻¹ + f x) = 1 + (n : ℝ) * f x := by
        rw [mul_add, mul_inv_cancel₀ hn_pos.ne']
      linarith
    · rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hn_pos]
      have hmul : (n : ℝ) * ((n : ℝ)⁻¹ + (x.val : ℝ)) = 1 + (n : ℝ) * (x.val : ℝ) := by
        rw [mul_add, mul_inv_cancel₀ hn_pos.ne']
      linarith
  by_contra hne
  have hpos : 0 < |f x - (x.val : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (|f x - (x.val : ℝ)|)⁻¹
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero] at hn
    exact not_lt.mpr (inv_nonneg.mpr hpos.le) hn
  have h1 := hclose n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h2 : (n : ℝ)⁻¹ < |f x - (x.val : ℝ)| := (inv_lt_comm₀ hn_pos hpos).mpr hn
  linarith

/-- Nonzero elements of `GeOneNNReal`. -/
@[expose] def geOnePosSet : Set GeOneNNReal := {x : GeOneNNReal | x ≠ 0}

/-- `GeOneNNReal` is `geOnePosSet`-decomposable. -/
theorem isADecomposable_geOne : IsADecomposable geOnePosSet := by
  refine IsADecomposable.of_tendsto (fun _ ha => ha)
    (fun a ha b hb => StrassenSemiring.mul_ne_zero ha hb)
    (fun m hm => StrassenSemiring.natCast_ne_zero hm)
    (fun s hs => ⟨s, hs, le_refl s⟩)
    (fun s hs => ?_)
  have hconst : ∀ n : ℕ, ((aLength geOnePosSet (s ^ n)).toNat : ℝ) ^ (n : ℝ)⁻¹ = 1 := by
    intro n
    have hpow : s ^ n ∈ geOnePosSet := StrassenSemiring.pow_ne_zero hs n
    rw [aLength_eq_one_of_mem (fun _ ha => ha) hpow]
    simp only [ENat.toNat_one, Nat.cast_one, Real.one_rpow]
  simp_rw [hconst]
  exact tendsto_const_nhds

/-- Concrete element `3/2 ∈ GeOneNNReal` with `subrank = 1`, `rank = 2`, and
`asymptoticSubrank = asymptoticRank = 3/2`. -/
@[expose] def threeHalves : GeOneNNReal :=
  ⟨(3 / 2 : NNReal), Or.inr (by rw [← NNReal.coe_le_coe]; norm_num)⟩

private theorem threeHalves_coe : (threeHalves.val : ℝ) = 3 / 2 := by
  change ((3 / 2 : NNReal) : ℝ) = 3 / 2
  norm_num

private theorem threeHalves_pow_coe (n : ℕ) : ((threeHalves ^ n).val : ℝ) = (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp only [pow_zero, OneMemClass.coe_one, NNReal.coe_one]
  | succ n ih =>
      simp only [pow_succ, MulMemClass.coe_mul, NNReal.coe_mul, ih, threeHalves_coe]

private theorem threeHalves_asymptoticSubrank : asymptoticSubrank threeHalves = 3 / 2 := by
  have hne : threeHalves ≠ 0 := by
    intro h
    have hv := congrArg (fun z : GeOneNNReal => (z.val : ℝ)) h
    norm_num [threeHalves_coe] at hv
  have hval : idSpectralPointGeOne threeHalves = 3 / 2 := threeHalves_coe
  have hsand :=
    asymptoticSubrank_le_spectralPoint_le_asymptoticRank idSpectralPointGeOne threeHalves
  refine le_antisymm (hsand.1.trans_eq hval) ?_
  have hlow : ∀ n : ℕ, 1 ≤ n →
      ((3 / 2 : ℝ) ^ n - 1) ^ (n : ℝ)⁻¹ ≤ (subrank (threeHalves ^ n) : ℝ) ^ (n : ℝ)⁻¹ := by
    intro n hn
    have hpow_gt : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hfl : (Nat.floor ((3 / 2 : ℝ) ^ n) : GeOneNNReal) ≤ threeHalves ^ n := by
      change (Nat.floor ((3 / 2 : ℝ) ^ n) : NNReal) ≤ (threeHalves ^ n).val
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast, threeHalves_pow_coe]
      exact Nat.floor_le (by positivity)
    have hsub : (3 / 2 : ℝ) ^ n - 1 ≤ (subrank (threeHalves ^ n) : ℝ) := by
      have h1 : (Nat.floor ((3 / 2 : ℝ) ^ n) : ℝ) ≤ (subrank (threeHalves ^ n) : ℝ) := by
        exact_mod_cast le_subrank_of_natCast_le hfl
      linarith [Nat.sub_one_lt_floor ((3 / 2 : ℝ) ^ n)]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hpow_gt) hsub (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hlim_sub : Tendsto (fun n : ℕ => ((3 / 2 : ℝ) ^ n - 1) ^ (n : ℝ)⁻¹) atTop (𝓝 (3 / 2)) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h12 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have := ((Real.continuous_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto 0).comp hinv
      simpa only [Function.comp_def, Real.rpow_zero] using this
    have hlow' : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n : ℝ)⁻¹ * (3 / 2 : ℝ))
        atTop (𝓝 (3 / 2)) := by
      simpa only [one_mul] using h12.mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' tendsto_const_nhds ?_ ?_
    · refine (eventually_ge_atTop 2).mono fun n hn => ?_
      have h2 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ n :=
        (by norm_num : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2).trans (pow_le_pow_right₀ (by norm_num) hn)
      have hrew : ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n) ^ (n : ℝ)⁻¹ =
          (1 / 2 : ℝ) ^ (n : ℝ)⁻¹ * (3 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
      rw [← hrew]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg n))
    · refine (eventually_ge_atTop 1).mono fun n hn => ?_
      have hle := Real.rpow_le_rpow (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
        (by linarith : (3 / 2 : ℝ) ^ n - 1 ≤ (3 / 2 : ℝ) ^ n) (inv_nonneg.mpr (Nat.cast_nonneg n))
      rwa [Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at hle
  exact le_of_tendsto_of_tendsto hlim_sub
    (tendsto_subrank_rpow (fun _ hu => geOne_one_le hu) hne)
    ((eventually_ge_atTop 1).mono fun n hn => hlow n hn)

private theorem threeHalves_asymptoticRank : asymptoticRank threeHalves = 3 / 2 := by
  have hval : idSpectralPointGeOne threeHalves = 3 / 2 := threeHalves_coe
  have hsand :=
    asymptoticSubrank_le_spectralPoint_le_asymptoticRank idSpectralPointGeOne threeHalves
  refine le_antisymm ?_ (hval ▸ hsand.2)
  have hhi : ∀ n : ℕ, 1 ≤ n →
      (rank (threeHalves ^ n) : ℝ) ^ (n : ℝ)⁻¹ ≤ ((2 : ℝ) * (3 / 2 : ℝ) ^ n) ^ (n : ℝ)⁻¹ := by
    intro n hn
    have hceil : threeHalves ^ n ≤ (Nat.ceil ((3 / 2 : ℝ) ^ n) : GeOneNNReal) := by
      change (threeHalves ^ n).val ≤ (Nat.ceil ((3 / 2 : ℝ) ^ n) : NNReal)
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast, threeHalves_pow_coe]
      exact Nat.le_ceil _
    have h1 : (rank (threeHalves ^ n) : ℝ) ≤ (3 / 2 : ℝ) ^ n + 1 := by
      have hr : (rank (threeHalves ^ n) : ℝ) ≤ (Nat.ceil ((3 / 2 : ℝ) ^ n) : ℝ) := by
        exact_mod_cast rank_le_of_le_natCast hceil
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ n)]
    have hpow_ge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hlim_hi : Tendsto (fun n : ℕ => ((2 : ℝ) * (3 / 2 : ℝ) ^ n) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (3 / 2)) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have := ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto 0).comp hinv
      simpa only [Function.comp_def, Real.rpow_zero] using this
    have hmul : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n : ℝ)⁻¹ * (3 / 2 : ℝ)) atTop (𝓝 (3 / 2)) := by
      simpa only [one_mul] using h2.mul tendsto_const_nhds
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
    dsimp only
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
      Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 3 / 2) (by omega)]
  exact le_of_tendsto_of_tendsto (tendsto_rank_rpow threeHalves) hlim_hi
    ((eventually_ge_atTop 1).mono fun n hn => hhi n hn)

/-- Non-vacuity witness for Section 2.5 (`subrank`, `rank`, Fekete limits, `IsGapped`) and
Corollary 2.14 (`evalImage_eq_Icc_asymptoticSubrank_asymptoticRank_of_duality`) on `3/2`. -/
theorem witness_geOne_corollary214 :
    subrank threeHalves = 1 ∧
    rank threeHalves = 2 ∧
    IsGapped threeHalves ∧
    asymptoticSubrank threeHalves = 3 / 2 ∧
    asymptoticRank threeHalves = 3 / 2 ∧
    evalImage threeHalves =
      Set.Icc (asymptoticSubrank threeHalves) (asymptoticRank threeHalves) := by
  have hne : threeHalves ≠ 0 := by
    intro h
    have hv := congrArg (fun z : GeOneNNReal => (z.val : ℝ)) h
    norm_num [threeHalves_coe] at hv
  have hval : idSpectralPointGeOne threeHalves = 3 / 2 := threeHalves_coe
  have hQ : subrank threeHalves = 1 := by
    refine le_antisymm ?_
      (le_subrank_of_natCast_le (by simpa only [Nat.cast_one] using geOne_one_le hne))
    have hle : (subrank threeHalves : ℝ) ≤ 3 / 2 := by
      simpa only [idSpectralPointGeOne.map_natCast, hval] using
        idSpectralPointGeOne.monotone (natCast_subrank_le threeHalves)
    have hlt2 : subrank threeHalves < 2 := by
      by_contra hge
      have : (2 : ℝ) ≤ (subrank threeHalves : ℝ) := by exact_mod_cast (not_lt.mp hge)
      linarith
    omega
  have hR : rank threeHalves = 2 := by
    refine le_antisymm (rank_le_of_le_natCast ?_) ?_
    · change threeHalves.val ≤ (2 : NNReal)
      rw [← NNReal.coe_le_coe, threeHalves_coe]
      norm_num
    · have hle : (3 / 2 : ℝ) ≤ (rank threeHalves : ℝ) := by
        simpa only [idSpectralPointGeOne.map_natCast, hval] using
          idSpectralPointGeOne.monotone (le_natCast_rank threeHalves)
      by_contra hlt
      have h1 : rank threeHalves ≤ 1 := by omega
      have : (rank threeHalves : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
  have hgap : IsGapped threeHalves := Or.inl ⟨2, by decide, by
    change ((2 : NNReal) : NNReal) ≤ (threeHalves ^ 2).val
    rw [← NNReal.coe_le_coe, threeHalves_pow_coe]
    norm_num⟩
  have himg : evalImage threeHalves = {3 / 2} := by
    ext y
    simp only [evalImage, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, rfl⟩
      rw [eq_idSpectralPointGeOne f]
      exact threeHalves_coe
    · rintro rfl
      exact ⟨idSpectralPointGeOne, threeHalves_coe⟩
  have hcov : ∀ f₀ : SpectralPoint GeOneNNReal,
      HasACoverProperty geOnePosSet ![f₀, idSpectralPointGeOne] := fun f₀ => by
    have heq : ![f₀, idSpectralPointGeOne] = fun _ => idSpectralPointGeOne := by
      funext i
      fin_cases i
      · exact eq_idSpectralPointGeOne f₀
      · rfl
    rw [heq]
    exact hasACoverProperty_const (fun _ ha => ha) idSpectralPointGeOne
  have hcor := evalImage_eq_Icc_asymptoticSubrank_asymptoticRank_of_duality
    isADecomposable_geOne idSpectralPointGeOne hcov threeHalves
    (by rw [himg, csInf_singleton, threeHalves_asymptoticSubrank])
    (by rw [himg, csSup_singleton, threeHalves_asymptoticRank])
  exact ⟨hQ, hR, hgap, threeHalves_asymptoticSubrank, threeHalves_asymptoticRank, hcor⟩

/-! ### Witness 3: Non-singleton 2-point spectrum semiring `{0} ∪ ([1, ∞) × [1, ∞))` -/

/-- Subsemiring `{0} ∪ ([1, ∞) × [1, ∞))` of `NNReal × NNReal` with two distinct spectral
points. -/
@[expose] def pairSubsemiring : Subsemiring (NNReal × NNReal) where
  carrier := {p : NNReal × NNReal | p = (0, 0) ∨ (1 ≤ p.1 ∧ 1 ≤ p.2)}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr ⟨le_refl 1, le_refl 1⟩
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨ha1, ha2⟩
    · simpa only [Prod.mk_zero_zero, zero_add] using hb
    · exact Or.inr
        ⟨ha1.trans (le_add_right (le_refl a.1)), ha2.trans (le_add_right (le_refl a.2))⟩
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨ha1, ha2⟩
    · left; exact Prod.ext (zero_mul b.1) (zero_mul b.2)
    · rcases hb with rfl | ⟨hb1, hb2⟩
      · left; exact Prod.ext (mul_zero a.1) (mul_zero a.2)
      · exact Or.inr
          ⟨by simpa only [Prod.fst_mul, one_mul] using mul_le_mul' ha1 hb1,
           by simpa only [Prod.snd_mul, one_mul] using mul_le_mul' ha2 hb2⟩

/-- Type alias for `{0} ∪ ([1, ∞) × [1, ∞)) ⊆ NNReal × NNReal`. -/
abbrev PairSemiring := pairSubsemiring

/-- `PairSemiring` is a Strassen semiring under coordinatewise operations and order. -/
instance instStrassenSemiringPair : StrassenSemiring PairSemiring where
  zero_le _ := ⟨bot_le, bot_le⟩
  add_le_add_left h u := ⟨add_le_add h.1 (le_refl u.val.1), add_le_add h.2 (le_refl u.val.2)⟩
  mul_le_mul_of_nonneg_left h u :=
    ⟨mul_le_mul_of_nonneg_left h.1 bot_le,
     mul_le_mul_of_nonneg_left h.2 bot_le⟩
  natCast_le_natCast_iff {m n} := by
    change ((m : NNReal) ≤ (n : NNReal) ∧ (m : NNReal) ≤ (n : NNReal)) ↔ m ≤ n
    simp only [and_self, Nat.cast_le]
  archimedean {s} hs t := by
    have hge : 1 ≤ s.val.1 ∧ 1 ≤ s.val.2 := by
      rcases s.property with h0 | h1
      · exact absurd (Subtype.ext h0) hs
      · exact h1
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge t.val.1
    obtain ⟨m₂, hm₂⟩ := exists_nat_ge t.val.2
    refine ⟨max m₁ m₂, ?_⟩
    change t.val.1 ≤ ((max m₁ m₂ : ℕ) : NNReal) * s.val.1 ∧
      t.val.2 ≤ ((max m₁ m₂ : ℕ) : NNReal) * s.val.2
    constructor
    · exact hm₁.trans ((Nat.cast_le.mpr (le_max_left m₁ m₂)).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge.1 (bot_le : (0 : NNReal) ≤ _)))
    · exact hm₂.trans ((Nat.cast_le.mpr (le_max_right m₁ m₂)).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hge.2 (bot_le : (0 : NNReal) ≤ _)))

/-- First coordinate projection spectral point on `PairSemiring`. -/
@[expose] def proj₁SpectralPoint : SpectralPoint PairSemiring where
  toFun p := (p.val.1 : ℝ)
  nonneg' p := NNReal.coe_nonneg p.val.1
  map_zero' := by simp only [ZeroMemClass.coe_zero, Prod.fst_zero, NNReal.coe_zero]
  map_one' := by simp only [OneMemClass.coe_one, Prod.fst_one, NNReal.coe_one]
  map_add' p q := by simp only [AddMemClass.coe_add, Prod.fst_add, NNReal.coe_add]
  map_mul' p q := by simp only [MulMemClass.coe_mul, Prod.fst_mul, NNReal.coe_mul]
  monotone' h := NNReal.coe_le_coe.mpr h.1

/-- Second coordinate projection spectral point on `PairSemiring`. -/
@[expose] def proj₂SpectralPoint : SpectralPoint PairSemiring where
  toFun p := (p.val.2 : ℝ)
  nonneg' p := NNReal.coe_nonneg p.val.2
  map_zero' := by simp only [ZeroMemClass.coe_zero, Prod.snd_zero, NNReal.coe_zero]
  map_one' := by simp only [OneMemClass.coe_one, Prod.snd_one, NNReal.coe_one]
  map_add' p q := by simp only [AddMemClass.coe_add, Prod.snd_add, NNReal.coe_add]
  map_mul' p q := by simp only [MulMemClass.coe_mul, Prod.snd_mul, NNReal.coe_mul]
  monotone' h := NNReal.coe_le_coe.mpr h.2

/-- Concrete element `(1, 2) ∈ PairSemiring` separating `proj₁SpectralPoint` and
`proj₂SpectralPoint`. -/
@[expose] def pairElem12 : PairSemiring :=
  ⟨(1, 2), Or.inr ⟨le_refl 1, by norm_num⟩⟩

/-- Non-singleton spectrum witness: `proj₁SpectralPoint ≠ proj₂SpectralPoint`, `CompactSpace`,
`T2Space`, `IsGapped`, and strict gap `Q~(1, 2) = 1 < 2 = R~(1, 2)`. -/
theorem witness_pairSemiring_nonsingleton :
    proj₁SpectralPoint ≠ proj₂SpectralPoint ∧
    CompactSpace (SpectralPoint PairSemiring) ∧
    T2Space (SpectralPoint PairSemiring) ∧
    IsGapped pairElem12 ∧
    asymptoticSubrank pairElem12 = 1 ∧
    asymptoticRank pairElem12 = 2 := by
  have h1 : proj₁SpectralPoint pairElem12 = 1 := by
    change ((1 : NNReal) : ℝ) = 1; norm_num
  have h2 : proj₂SpectralPoint pairElem12 = 2 := by
    change ((2 : NNReal) : ℝ) = 2; norm_num
  have hne : proj₁SpectralPoint ≠ proj₂SpectralPoint := by
    intro h
    have hv := congrArg (fun f : SpectralPoint PairSemiring => f pairElem12) h
    linarith
  have hgap : IsGapped pairElem12 := Or.inr ⟨proj₁SpectralPoint, h1⟩
  have hsand1 := asymptoticSubrank_le_spectralPoint_le_asymptoticRank proj₁SpectralPoint pairElem12
  have hsand2 := asymptoticSubrank_le_spectralPoint_le_asymptoticRank proj₂SpectralPoint pairElem12
  have hQ : asymptoticSubrank pairElem12 = 1 := by
    refine le_antisymm (hsand1.1.trans_eq h1) ?_
    have hbdd : BddAbove
        ((fun n : ℕ => (subrank (pairElem12 ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
      refine ⟨1, ?_⟩
      rintro r ⟨n, hn, rfl⟩
      have hle : (subrank (pairElem12 ^ n) : ℝ) ≤ 1 := by
        simpa only [proj₁SpectralPoint.map_natCast, proj₁SpectralPoint.map_pow, h1, one_pow] using
          proj₁SpectralPoint.monotone (natCast_subrank_le (pairElem12 ^ n))
      have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr (Nat.cast_nonneg n))
      rwa [Real.one_rpow] at hr
    have hsub1 : (1 : ℝ) ≤ (subrank (pairElem12 ^ 1) : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ := by
      simp only [pow_one, Nat.cast_one, inv_one, Real.rpow_one]
      have hle1 : ((1 : ℕ) : PairSemiring) ≤ pairElem12 := by
        rw [Nat.cast_one]
        change ((1 : NNReal) ≤ (1 : NNReal) ∧ (1 : NNReal) ≤ (2 : NNReal))
        exact ⟨le_refl 1, by norm_num⟩
      exact_mod_cast le_subrank_of_natCast_le hle1
    exact hsub1.trans (le_csSup hbdd ⟨1, le_refl 1, rfl⟩)
  have hR : asymptoticRank pairElem12 = 2 := by
    refine le_antisymm ?_ (h2 ▸ hsand2.2)
    have hbdd : BddBelow ((fun n : ℕ => (rank (pairElem12 ^ n) : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) :=
      ⟨0, by rintro _ ⟨n, _, rfl⟩; exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
    have hr1 : (rank (pairElem12 ^ 1) : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
      simp only [pow_one, Nat.cast_one, inv_one, Real.rpow_one]
      have hle2 : pairElem12 ≤ ((2 : ℕ) : PairSemiring) := by
        change ((1 : NNReal) ≤ (2 : NNReal) ∧ (2 : NNReal) ≤ (2 : NNReal))
        exact ⟨by norm_num, le_refl 2⟩
      exact_mod_cast rank_le_of_le_natCast hle2
    exact (csInf_le hbdd ⟨1, le_refl 1, rfl⟩).trans hr1
  exact ⟨hne, inferInstance, inferInstance, hgap, hQ, hR⟩

/-! ### Automation (`simp` and `scoped grind`) API checks -/

/-- Exercise exported `scoped grind` equations and patterns on `StrassenSemiring`, `SpectralPoint`,
`aLength`, `spectralVal`, `geomAvg`, `pairWeight`, `spectralInterp`, `contractionMap`, `subrank`,
and `rank`. -/
theorem witness_grind_api {S : Type*} [StrassenSemiring S] {A : Set S} (hA : IsADecomposable A)
    (f₀ f₁ : SpectralPoint S) (hcov : ∀ f : SpectralPoint S, HasACoverProperty A ![f, f₁])
    {w : S → ℝ} (hw : IsAGood A w) (s t : S) (m n : ℕ) (hm : 1 ≤ m)
    {r : ℕ} (g : Fin r → SpectralPoint S) {θ : Fin r → ℝ} (hθ : IsProbSimplex θ)
    (l : List S) (J : Finset ℕ) (u : ℕ → S) (τ : I) :
    ((0 : S) ≤ s) ∧
    (((m : S) ≤ (n : S)) ↔ m ≤ n) ∧
    ((s ≤ 0) ↔ s = 0) ∧
    (0 ≤ f₀ s) ∧
    (f₀ 0 = 0 ∧ f₀ 1 = 1 ∧ f₀ (s + t) = f₀ s + f₀ t ∧ f₀ (s * t) = f₀ s * f₀ t) ∧
    (f₀ (m : S) = m ∧ f₀ (s ^ n) = f₀ s ^ n ∧ f₀ l.sum = (l.map f₀).sum ∧
      f₀ (∑ i ∈ J, u i) = ∑ i ∈ J, f₀ (u i) ∧ f₀ (∏ i ∈ J, u i) = ∏ i ∈ J, f₀ (u i)) ∧
    (aLength A 0 = 0 ∧ spectralVal A w 0 = 0 ∧
      spectralPointOfAGood hA hw s = spectralVal A w s) ∧
    (geomAvg g θ (s * t) = geomAvg g θ s * geomAvg g θ t ∧ geomAvg g θ (m : S) = m ∧
      pairWeight f₀ f₁ τ s = geomAvg ![f₀, f₁] ![1 - (τ : ℝ), (τ : ℝ)] s) ∧
    (spectralInterp hA (hcov f₀) τ.property s = spectralInterpVal A f₀ f₁ τ s ∧
      spectralInterp hA (hcov f₀) (left_mem_Icc.mpr zero_le_one) = f₀ ∧
      spectralInterp hA (hcov f₀) (right_mem_Icc.mpr zero_le_one) = f₁) ∧
    (contractionMap hA f₁ hcov (f₀, 0) = f₀ ∧ contractionMap hA f₁ hcov (f₀, 1) = f₁ ∧
      contractionMap hA f₁ hcov (f₁, τ) = f₁) ∧
    (subrank (0 : S) = 0 ∧ rank (0 : S) = 0 ∧ subrank (m : S) = m ∧ rank (m : S) = m ∧
      subrank s ≤ rank s) := by
  have h1 : (0 : S) ≤ s := by grind
  have h2 : ((m : S) ≤ (n : S)) ↔ m ≤ n := by grind
  have h3 : (s ≤ 0) ↔ s = 0 := by grind
  have h4 : 0 ≤ f₀ s := by grind
  have h5 : f₀ 0 = 0 ∧ f₀ 1 = 1 ∧ f₀ (s + t) = f₀ s + f₀ t ∧ f₀ (s * t) = f₀ s * f₀ t := by grind
  have h6 : f₀ (m : S) = m ∧ f₀ (s ^ n) = f₀ s ^ n ∧ f₀ l.sum = (l.map f₀).sum ∧
      f₀ (∑ i ∈ J, u i) = ∑ i ∈ J, f₀ (u i) ∧ f₀ (∏ i ∈ J, u i) = ∏ i ∈ J, f₀ (u i) := by grind
  have h7 : aLength A 0 = 0 ∧ spectralVal A w 0 = 0 ∧
      spectralPointOfAGood hA hw s = spectralVal A w s := by
    have hAsub := hA.subset_ne_zero
    grind
  have h8 : geomAvg g θ (s * t) = geomAvg g θ s * geomAvg g θ t ∧ geomAvg g θ (m : S) = m ∧
      pairWeight f₀ f₁ τ s = geomAvg ![f₀, f₁] ![1 - (τ : ℝ), (τ : ℝ)] s := by grind
  have h9 : spectralInterp hA (hcov f₀) τ.property s = spectralInterpVal A f₀ f₁ τ s ∧
      spectralInterp hA (hcov f₀) (left_mem_Icc.mpr zero_le_one) = f₀ ∧
      spectralInterp hA (hcov f₀) (right_mem_Icc.mpr zero_le_one) = f₁ := by grind
  have h10 : contractionMap hA f₁ hcov (f₀, 0) = f₀ ∧ contractionMap hA f₁ hcov (f₀, 1) = f₁ ∧
      contractionMap hA f₁ hcov (f₁, τ) = f₁ := by grind
  have h11 : subrank (0 : S) = 0 ∧ rank (0 : S) = 0 ∧ subrank (m : S) = m ∧ rank (m : S) = m ∧
      subrank s ≤ rank s := by grind
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Exercise exported `@[simp]` normal-form equations via terminal `simp`. -/
theorem witness_simp_api {S : Type*} [StrassenSemiring S] {A : Set S} (hA : IsADecomposable A)
    (f₀ f₁ : SpectralPoint S) (hcov : ∀ f : SpectralPoint S, HasACoverProperty A ![f, f₁])
    {w : S → ℝ} (hw : IsAGood A w) (s t : S) (m : ℕ) (hm : 1 ≤ m)
    {r : ℕ} (g : Fin r → SpectralPoint S) {θ : Fin r → ℝ} (hθ : IsProbSimplex θ) (τ : I) :
    (aLength A 0 = 0) ∧
    (spectralPointOfAGood hA hw s = spectralVal A w s) ∧
    (geomAvg g θ (s * t) = geomAvg g θ s * geomAvg g θ t) ∧
    (geomAvg g θ (m : S) = m) ∧
    (pairWeight f₀ f₁ τ s = geomAvg ![f₀, f₁] ![1 - (τ : ℝ), (τ : ℝ)] s) ∧
    (spectralInterp hA (hcov f₀) τ.property s = spectralInterpVal A f₀ f₁ τ s) ∧
    (spectralInterp hA (hcov f₀) (left_mem_Icc.mpr zero_le_one) = f₀) ∧
    (spectralInterp hA (hcov f₀) (right_mem_Icc.mpr zero_le_one) = f₁) ∧
    (contractionMap hA f₁ hcov (f₀, 0) = f₀) ∧
    (contractionMap hA f₁ hcov (f₀, 1) = f₁) ∧
    (contractionMap hA f₁ hcov (f₁, τ) = f₁) ∧
    (subrank (0 : S) = 0) ∧
    (rank (0 : S) = 0) ∧
    (subrank (m : S) = m) ∧
    (rank (m : S) = m) := by
  have h1 : aLength A 0 = 0 := by simp
  have h2 : spectralPointOfAGood hA hw s = spectralVal A w s := by simp
  have h3 : geomAvg g θ (s * t) = geomAvg g θ s * geomAvg g θ t := by simp
  have h4 : geomAvg g θ (m : S) = m := by simp [hθ, hm]
  have h5 : pairWeight f₀ f₁ τ s = geomAvg ![f₀, f₁] ![1 - (τ : ℝ), (τ : ℝ)] s := by simp
  have h6 : spectralInterp hA (hcov f₀) τ.property s = spectralInterpVal A f₀ f₁ τ s := by simp
  have h7 : spectralInterp hA (hcov f₀) (left_mem_Icc.mpr zero_le_one) = f₀ := by simp
  have h8 : spectralInterp hA (hcov f₀) (right_mem_Icc.mpr zero_le_one) = f₁ := by simp
  have h9 : contractionMap hA f₁ hcov (f₀, 0) = f₀ := by simp
  have h10 : contractionMap hA f₁ hcov (f₀, 1) = f₁ := by simp
  have h11 : contractionMap hA f₁ hcov (f₁, τ) = f₁ := by simp
  have h12 : subrank (0 : S) = 0 := by simp
  have h13 : rank (0 : S) = 0 := by simp
  have h14 : subrank (m : S) = m := by simp
  have h15 : rank (m : S) = m := by simp
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

end Cslib.Tests.StrassenSpectrum
