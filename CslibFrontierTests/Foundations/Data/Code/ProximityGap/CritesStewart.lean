/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.FRI.ProximityGapObstruction
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-!
# Client Tests for Crites–Stewart Reed–Solomon Proximity Gap Disproofs and Protocol Bridges

Exercises `CslibFrontier.Foundations.Data.Code.ProximityGap.Capacity.CritesStewart` and
`CslibFrontier.Crypto.Protocols.FRI.ProximityGapObstruction` via ordinary `module` imports
(no `import all`, no `native_decide`, zero public exports) with concrete kernel-checked finite-field
witnesses:

1. **`ZMod 11` (`n = 5, k = 1, e = 2`) quotient-line & CA-to-list-decoding witnesses:**
   instantiates `quotientLine_isCorrelatedAgreeLe`, `quotientLineDir_hammingDist_ge`,
   `critesStewart_listCounterexample_to_lineBadSet` (on an explicit word with 2 distinct
   degree-`< 2` codewords within Hamming distance `2`),
   `critesStewart_correlatedAgreement_implies_listDecodable`,
   `critesStewart_mca_implies_listDecodable`,
   `critesStewart_correlatedAgreement_implies_listDecodable_two_mul`, and
   `rsProximityFoldingScheme_soundness_implies_listDecodable`.
2. **`GaloisField 3 2` (`𝔽_9`, `q = 3, r = 1, k = 2, e = 5`) error-probability-1 & folding break:**
   instantiates `critesStewart_errorProbOne_affineLine` (exact `lineBadSet = univ` and
   `mcaBadSet = univ` past the Johnson bound `16 < 18`) and
   `rsProximityFoldingScheme_errorProbOne_break` (`Game.succProbability = 1`, refuting
   `FoldingSoundness (8 / 9)` and `FoldingKSpecialSoundness 9`).
3. **`GaloisField 2 4` (`𝔽_16`, `q = 4`) higher-dimension error-1 & pure MCA-vs-CA separation:**
   instantiates `critesStewart_errorProbOne_affineLine` at `r = 2, k = 3, e = 11` (`25 < 48`) and
   `critesStewart_mca_strictly_stronger_than_ca` (CA holds at agreement `≥ 3`, yet
   `15 ≤ |mcaBadSet|` out of `16`).
4. **`GaloisField 2 4 ↪ GaloisField 2 8` (`𝔽_16 ⊂ 𝔽_256`) DEEP-FRI & large-field refutations:**
   instantiates `critesStewart_refutes_deepfri_listDecodability`,
   `critesStewart_bkr_superpolynomial_ca_mca_lower_bound`, and
   `critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca 100 3 1000000`.
5. **`ZMod 17` binary `FRISmoothParams` (`d = 3, m = 1, ω = 2`) round-by-round curve-gap bridges:**
   instantiates `friSmooth_weightedCurveGap_implies_listDecodable` and
   `friSmooth_weightedCurveEscape_lower_bound_of_listCounterexample`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.ProximityGap.CritesStewart

open scoped NNReal ENNReal
open Cslib.Code Cslib.Code.Capacity Cslib.Crypto Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.FRI Finset Polynomial

private instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ### 1. Concrete `ZMod 11` Witnesses for `(X - β)` Quotient Line & Theorem 2 -/

/-- Five distinct evaluation points `0, 1, 2, 3, 4` in `ZMod 11`. -/
private def alpha11 : Fin 5 → ZMod 11 := fun i => (i.val : ZMod 11)

private theorem alpha11_injective : Function.Injective alpha11 := by
  intro a b h
  have hmod : a.val % 11 = b.val % 11 := by
    have := congrArg ZMod.val h
    simpa only [alpha11, ZMod.val_natCast] using this
  rw [Nat.mod_eq_of_lt (by omega : a.val < 11), Nat.mod_eq_of_lt (by omega : b.val < 11)] at hmod
  exact Fin.ext hmod

/-- Concrete `(X - β)` quotient-line witness over `ZMod 11` (`n = 5, k = 1, e = 2`):
the word `u = ![0, 1, 2, 0, 0]` agrees on `3` points (distance `2`) with both `0` (at `0, 3, 4`)
and `X` (at `0, 1, 2`), two distinct codewords in `reedSolomon alpha11 2`. -/
private theorem zmod11_quotientLine_listCounterexample :
    ∃ β : ZMod 11, (∀ i : Fin 5, alpha11 i ≠ β) ∧
      let u : Fin 5 → ZMod 11 := ![0, 1, 2, 0, 0]
      let u₀ := quotientLineBase alpha11 β u
      let u₁ := quotientLineDir alpha11 β
      IsCorrelatedAgreeLe (reedSolomon alpha11 1 : Set (Fin 5 → ZMod 11)) u₀ u₁ 1 ∧
      mcaBadSet (reedSolomon alpha11 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁ =
        lineBadSet (reedSolomon alpha11 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁ ∧
      2 ≤ (lineBadSet (reedSolomon alpha11 1 : Set (Fin 5 → ZMod 11)) 2 u₀ u₁).card := by
  let u : Fin 5 → ZMod 11 := ![0, 1, 2, 0, 0]
  let c₀ : Fin 5 → ZMod 11 := fun _ => 0
  let c₁ : Fin 5 → ZMod 11 := fun i => alpha11 i
  have hc₀_mem : c₀ ∈ reedSolomon alpha11 2 := (reedSolomon alpha11 2).zero_mem
  have hc₁_mem : c₁ ∈ reedSolomon alpha11 2 := by
    have hdeg : (X : (ZMod 11)[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_X]; decide
    simpa [c₁] using eval_mem_reedSolomon alpha11 hdeg
  have hne : c₀ ≠ c₁ := fun h => by
    have := congrFun h 1
    simp [c₀, c₁, alpha11] at this
  have hd₀ : hammingDist u c₀ ≤ 2 := by decide
  have hd₁ : hammingDist u c₁ ≤ 2 := by decide
  let L : Finset (Fin 5 → ZMod 11) := {c₀, c₁}
  have hL_card : L.card = 2 := Finset.card_pair hne
  obtain ⟨β, hβ_ne, hca, hmca, hbound⟩ :=
    critesStewart_listCounterexample_to_lineBadSet alpha11_injective (k := 1) (e := 2)
      (by decide) (by decide) u L (Finset.insert_nonempty _ _) fun c hc => by
        simp only [L, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨hc₀_mem, hd₀⟩
        · exact ⟨hc₁_mem, hd₁⟩
  rw [hL_card, Fintype.card_fin, ZMod.card] at hbound
  dsimp only [u] at hbound
  exact ⟨β, hβ_ne, hca, hmca, by omega⟩

/-- Concrete `ZMod 11` instantiation of Crites–Stewart Theorem 2 (`CA`, `MCA`, `2 * E`, and
`ZK.FoldingScheme` soundness implying `IsListDecodable`). -/
private theorem zmod11_theorem2_implications :
    (HasLineCorrelatedAgreement (reedSolomon alpha11 1 : Set (Fin 5 → ZMod 11)) 2 2 →
      IsListDecodable (reedSolomon alpha11 2 : Set (Fin 5 → ZMod 11)) ((2 : ℝ) / 5) 2) ∧
    (HasLineMutualCorrelatedAgreement (reedSolomon alpha11 1 : Set (Fin 5 → ZMod 11)) 2 2 →
      IsListDecodable (reedSolomon alpha11 2 : Set (Fin 5 → ZMod 11)) ((2 : ℝ) / 5) 2) ∧
    (HasLineCorrelatedAgreement (reedSolomon alpha11 1 : Set (Fin 5 → ZMod 11)) 2 2 →
      IsListDecodable (reedSolomon alpha11 2 : Set (Fin 5 → ZMod 11)) ((2 : ℝ) / 5) 4) ∧
    ((rsProximityFoldingScheme alpha11 1 2).FoldingSoundness ((2 : ℝ≥0) / 11) →
      IsListDecodable (reedSolomon alpha11 2 : Set (Fin 5 → ZMod 11)) ((2 : ℝ) / 5) 2) := by
  have hnQ : Fintype.card (Fin 5) < Fintype.card (ZMod 11) := by decide
  have hke : 1 + 2 < Fintype.card (Fin 5) := by decide
  have hEk : 2 * 1 < Fintype.card (ZMod 11) - Fintype.card (Fin 5) := by decide
  have hL : 2 * (Fintype.card (ZMod 11) - Fintype.card (Fin 5) - 1) /
      (Fintype.card (ZMod 11) - Fintype.card (Fin 5) - 2 * 1) = 2 := by decide
  have hcard5 : (Fintype.card (Fin 5) : ℝ) = 5 := by norm_num
  have hcard11 : (Fintype.card (ZMod 11) : ℝ≥0) = 11 := by norm_num
  refine ⟨fun hca => ?_, fun hmca => ?_, fun hca => ?_, fun hsound => ?_⟩
  · simpa only [hL, hcard5, Nat.cast_ofNat] using
      critesStewart_correlatedAgreement_implies_listDecodable alpha11_injective hnQ hke hEk hca
  · simpa only [hL, hcard5, Nat.cast_ofNat] using
      critesStewart_mca_implies_listDecodable alpha11_injective hnQ hke hEk hmca
  · have h2Ek : 2 * 2 * 1 ≤ Fintype.card (ZMod 11) - Fintype.card (Fin 5) := by decide
    simpa only [hcard5, Nat.cast_ofNat] using
      critesStewart_correlatedAgreement_implies_listDecodable_two_mul alpha11_injective
        hnQ hke h2Ek hca
  · simpa only [hL, hcard5, Nat.cast_ofNat] using
      rsProximityFoldingScheme_soundness_implies_listDecodable alpha11_injective hnQ hke hEk
        (by rw [hcard11]; norm_num) hsound

/-! ### 2. Concrete `GaloisField 3 2` (`𝔽_9`) Error-Probability-1 & `ZK.FoldingScheme` Break -/

/-- Over `𝔽_9 = GaloisField 3 2` (`q = 3, r = 1, k = 2, e = 5`), every scalar is bad for both CA
and WHIR MCA past the Johnson bound (`16 < 18`), and proximity-relaxed RS folding breaks with
exact success probability `1` (refuting `FoldingSoundness (8 / 9)` and `9`-special soundness). -/
private theorem gf9_errorProbOne_and_foldingBreak :
    let F := GaloisField 3 2
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    let Code : Set (F → F) := (reedSolomon (id : F → F) 2 : Set (F → F))
    lineBadSet Code 5 (frobPowerBase 3 1) (frobPowerDir 3 1) = univ ∧
    mcaBadSet Code 5 (frobPowerBase 3 1) (frobPowerDir 3 1) = univ ∧
    Game.succProbability
      ((rsProximityFoldingScheme (id : F → F) 2 5).soundnessGame
        (rsProximityCheatingProver (id : F → F) 2 5)
        (frobPowerBase 3 1) (frobPowerDir 3 1)) = 1 ∧
    ¬(rsProximityFoldingScheme (id : F → F) 2 5).FoldingSoundness ((8 : ℝ≥0) / 9) ∧
    ∀ extract, ¬(rsProximityFoldingScheme (id : F → F) 2 5).FoldingKSpecialSoundness 9 extract := by
  classical
  let F := GaloisField 3 2
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (3 ^ 1) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]
    decide
  obtain ⟨_, _, _, hline, hmca, _⟩ :=
    critesStewart_errorProbOne_affineLine (F := F) (p := 3) (a := 1) (r := 1)
      le_rfl hcard le_rfl (by decide) (Or.inl ⟨rfl, by decide⟩)
  obtain ⟨_, _, hprob1, hnsound, hnkss⟩ :=
    rsProximityFoldingScheme_errorProbOne_break (F := F) (p := 3) (a := 1)
      le_rfl hcard (by decide)
  exact ⟨hline, hmca, hprob1, hnsound ((8 : ℝ≥0) / 9) (by norm_num),
    fun extract => hnkss 9 extract (by decide)⟩

/-! ### 3. Concrete `GaloisField 2 4` (`𝔽_16`) Higher-Dimension Error-1 & Pure MCA-vs-CA -/

/-- Over `𝔽_16 = GaloisField 2 4` (`q = 4`):
1. at `r = 2, k = 3, e = 11` (`25 < 48`), every scalar is bad for both CA and WHIR MCA;
2. at `k = 2, e = 13`, there exists a pair `(u₀', u₁')` that satisfies correlated agreement at
   agreement `≥ 3` yet has at least `15` MCA bad scalars out of `16`. -/
private theorem gf16_higherDim_errorProbOne_and_mcaSeparation :
    let F := GaloisField 2 4
    letI : Fintype F := Fintype.ofFinite F
    letI : DecidableEq F := Classical.decEq F
    let Code3 : Set (F → F) := (reedSolomon (id : F → F) 3 : Set (F → F))
    let Code2 : Set (F → F) := (reedSolomon (id : F → F) 2 : Set (F → F))
    mcaBadSet Code3 11 (frobPowerBase 4 2) (frobPowerDir 4 2) = univ ∧
    ∃ u₀' u₁' : F → F,
      (∃ (T : Finset F) (v₀ v₁ : F → F),
        v₀ ∈ Code2 ∧ v₁ ∈ Code2 ∧ 3 ≤ T.card ∧ ∀ x ∈ T, u₀' x = v₀ x ∧ u₁' x = v₁ x) ∧
      15 ≤ (mcaBadSet Code2 13 u₀' u₁').card := by
  classical
  let F := GaloisField 2 4
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = (2 ^ 2) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by decide)]
    decide
  obtain ⟨_, _, _, _, hmca3, _⟩ :=
    critesStewart_errorProbOne_affineLine (F := F) (p := 2) (a := 2) (r := 2)
      (by decide) hcard (by decide) (by decide) (Or.inr le_rfl)
  obtain ⟨_, u₀', u₁', hca2, hmca2⟩ :=
    critesStewart_mca_strictly_stronger_than_ca (F := F) (p := 2) (a := 2)
      (by decide) hcard (by decide)
  exact ⟨hmca3, u₀', u₁', hca2, hmca2⟩

/-! ### 4. Concrete `𝔽_16 ⊂ 𝔽_256` DEEP-FRI Refutation & Arbitrarily-Large-Field Disproof -/

/-- Over the finite-field tower `𝔽_16 ⊂ 𝔽_256` (`p = 2, m = 4, d = 2`), instantiates both
`critesStewart_refutes_deepfri_listDecodability` (`¬ IsListDecodable ... 16`) and
`critesStewart_bkr_superpolynomial_ca_mca_lower_bound` (`gaussianBinom 2 4 2 = 35 > 16`), plus
`critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca 100 3 1000000`. -/
private theorem gf16_in_gf256_deepfri_and_largeField :
    (∃ (Fq K : Type) (_ : Field Fq) (_ : Field K) (_ : Fintype Fq) (_ : Fintype K)
        (_ : DecidableEq K) (_ : Algebra Fq K),
        Fintype.card Fq = 16 ∧ Fintype.card K = 256 ∧
        ¬IsListDecodable (reedSolomon (algebraMap Fq K) 3 : Set (Fq → K)) ((12 : ℝ) / 16) 16 ∧
        ∃ β : K, (∀ x : Fq, algebraMap Fq K x ≠ β) ∧
          let u : Fq → K := fun x => (algebraMap Fq K x) ^ 4
          let u₀ := quotientLineBase (algebraMap Fq K) β u
          let u₁ := quotientLineDir (algebraMap Fq K) β
          35 * 240 ≤
            (mcaBadSet (reedSolomon (algebraMap Fq K) 2 : Set (Fq → K)) 12 u₀ u₁).card *
              (240 + 34 * 2)) ∧
    (∃ (K ι : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype ι)
        (α : ι → K) (_ : Function.Injective α) (k e : ℕ) (u₀ u₁ : ι → K),
        1000000 ≤ Fintype.card K ∧
        (100 : ℝ) * (Fintype.card ι : ℝ) ^ 3 / (Fintype.card K : ℝ) <
          ((mcaBadSet (reedSolomon α k : Set (ι → K)) e u₀ u₁).card : ℝ) /
            (Fintype.card K : ℝ)) := by
  classical
  obtain ⟨Fq, K, _, _, _, _, _, _, _, _, _, hcardq, hcardK, _⟩ :=
    exists_finiteField_powerBasis 2 4 2 (by decide) (by decide)
  let : DecidableEq K := Classical.decEq K
  obtain ⟨_, _, hdeep⟩ :=
    critesStewart_refutes_deepfri_listDecodability (p := 2) (m := 4) (Fq := Fq) (K := K)
      le_rfl hcardq
  obtain ⟨_, _, _, β, hβ_ne, _, _, hbound⟩ :=
    critesStewart_bkr_superpolynomial_ca_mca_lower_bound (p := 2) (m := 4) (Fq := Fq) (K := K)
      le_rfl hcardq (by rw [hcardK]; decide)
  have hgb : gaussianBinom 2 4 2 = 35 := by decide
  have hdeep16 : ¬IsListDecodable (reedSolomon (algebraMap Fq K) 3 : Set (Fq → K))
      ((12 : ℝ) / 16) 16 := by
    have h := hdeep 16 (by decide)
    have hρ : (((2 ^ 4 - 2 ^ (4 / 2) : ℕ) : ℝ) / ((2 ^ 4 : ℕ) : ℝ)) = (12 : ℝ) / 16 := by
      norm_num
    rwa [hρ] at h
  have hbound' : 35 * 240 ≤
      (mcaBadSet (reedSolomon (algebraMap Fq K) 2 : Set (Fq → K)) 12
        (quotientLineBase (algebraMap Fq K) β fun x => (algebraMap Fq K x) ^ 4)
        (quotientLineDir (algebraMap Fq K) β)).card * (240 + 34 * 2) := by
    rw [hcardK, hgb] at hbound
    exact hbound
  obtain ⟨K', ι', _, _, _, _, α', hα', k', e', u₀', u₁', hQ', _, _, _, _, _, _, _, hfrac'⟩ :=
    critesStewart_arbitrarilyLargeField_refutes_poly_ca_mca 100 3 1000000
  exact ⟨⟨Fq, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hcardq, hcardK, hdeep16, β, hβ_ne, hbound'⟩,
    ⟨K', ι', inferInstance, inferInstance, inferInstance, inferInstance, α', hα', k', e', u₀', u₁',
      hQ', hfrac'⟩⟩

/-! ### 5. Concrete `ZMod 17` Binary `FRISmoothParams` Round-by-Round Bridge -/

/-- Primitive `8 = 2 ^ 3`-th root of unity `2 : ZMod 17` (`2 ^ 4 = 16 = -1`, `2 ^ 8 = 1`). -/
private theorem isPrimitiveRoot_two_zmod17 : IsPrimitiveRoot (2 : ZMod 17) (2 ^ 3) := by
  refine IsPrimitiveRoot.iff_def (2 : ZMod 17) 8 |>.2 ⟨by decide, fun l hl => ?_⟩
  have hmod : (2 : ZMod 17) ^ (l % 8) = 1 := by
    have hdiv := Nat.div_add_mod l 8
    have h8 : (2 : ZMod 17) ^ 8 = 1 := by decide
    calc
      (2 : ZMod 17) ^ (l % 8) = ((2 : ZMod 17) ^ 8) ^ (l / 8) * (2 : ZMod 17) ^ (l % 8) := by
        rw [h8, one_pow, one_mul]
      _ = (2 : ZMod 17) ^ (8 * (l / 8) + l % 8) := by rw [pow_add, pow_mul]
      _ = 1 := by rw [hdiv, hl]
  have hlt : l % 8 < 8 := Nat.mod_lt l (by decide)
  have hz : l % 8 = 0 := by
    revert hmod
    generalize l % 8 = r at hlt ⊢
    interval_cases r <;> decide
  exact Nat.dvd_of_mod_eq_zero hz

/-- Concrete 1-round binary smooth FRI parameter bundle over `ZMod 17` (`d = 3, m = 1, kFinal = 1`,
round-1 domain size `n₁ = 4`, dimension `k₁ = 1`). -/
private abbrev friParams17 : FRISmoothParams (ZMod 17) where
  d := 3
  m := 1
  stepLog := fun _ => 1
  kFinal := 1
  q := 1
  g := 1
  ω := 2
  hstepPos := fun _ => le_rfl
  htotal := by decide
  hkPos := le_rfl
  hkLe := by decide
  hg := by decide
  h2 := by decide
  hω := isPrimitiveRoot_two_zmod17

/-- Concrete `ZMod 17` instantiation of `friSmooth_weightedCurveGap_implies_listDecodable` and
`friSmooth_weightedCurveEscape_lower_bound_of_listCounterexample` at round `0` (`n₁ = 4, k₁ = 1,
a = 2, e = 2`, `B = 2 * 2 - 1 = 3`). -/
private theorem zmod17_friSmooth_bridge :
    friParams17.domainSize 1 = 4 ∧
    (WeightedCurveGapPerRound friParams17 3 (fun _ => 2) →
      IsListDecodable
        (reedSolomon (friParams17.eval 1) 2 : Set (Fin (friParams17.domainSize 1) → ZMod 17))
        ((2 : ℝ) / 4) 2) ∧
    (∀ {ε_commit : Fin 1 → ℝ≥0∞},
      WeightedCurveEscapePerRound friParams17 3 ε_commit →
      ((2 * 13 : ℕ) : ℝ≥0∞) ≤ (ε_commit 0 * (17 : ℝ≥0∞)) * ((13 + 1 : ℕ) : ℝ≥0∞)) := by
  have hdom : friParams17.domainSize 1 = 4 := by decide
  have hbin : friParams17.stepLog 0 = 1 := rfl
  have hka : friParams17.dim 1 < 2 := by decide
  have han : 2 ≤ friParams17.domainSize 1 := by decide
  have hnQ : friParams17.domainSize 1 < Fintype.card (ZMod 17) := by decide
  have hBk : 2 * friParams17.dim 1 < Fintype.card (ZMod 17) - friParams17.domainSize 1 := by decide
  refine ⟨hdom, fun hgap => ?_, fun {ε_commit} hesc => ?_⟩
  · have hld := friSmooth_weightedCurveGap_implies_listDecodable friParams17 0 hbin hka han hnQ
      hBk hgap
    dsimp only [Fin.val_zero, Nat.zero_add] at hld
    have hL : 2 * (Fintype.card (ZMod 17) - friParams17.domainSize 1 - friParams17.dim 1) /
        (Fintype.card (ZMod 17) - friParams17.domainSize 1 - 2 * friParams17.dim 1) = 2 := by
      decide
    have hdim1 : friParams17.dim 1 = 1 := by decide
    have hρ : (((friParams17.domainSize 1 - 2 : ℕ) : ℝ) /
        ((friParams17.domainSize 1 : ℕ) : ℝ)) = (2 : ℝ) / 4 := by
      rw [hdom]; norm_num
    rw [hL, hdim1, hρ] at hld
    exact hld
  · let u : Fin (friParams17.domainSize 1) → ZMod 17 := fun j =>
      if j.val < 2 then 0 else friParams17.eval 1 j
    let c₀ : Fin (friParams17.domainSize 1) → ZMod 17 := 0
    let c₁ : Fin (friParams17.domainSize 1) → ZMod 17 := fun j => friParams17.eval 1 j
    have hc₀_mem : c₀ ∈ reedSolomon (friParams17.eval 1) 2 :=
      (reedSolomon (friParams17.eval 1) 2).zero_mem
    have hc₁_mem : c₁ ∈ reedSolomon (friParams17.eval 1) 2 := by
      have hdeg : (X : (ZMod 17)[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_X]; decide
      simpa [c₁] using eval_mem_reedSolomon (friParams17.eval 1) hdeg
    have hne : c₀ ≠ c₁ := fun h => by
      have h0 := congrFun h ⟨0, by positivity⟩
      have hnz : friParams17.eval 1 ⟨0, by positivity⟩ ≠ 0 :=
        cosetEval_ne_zero friParams17.hg friParams17.hω (by decide) ⟨0, by positivity⟩
      exact hnz h0.symm
    have hd₀ : hammingDist u c₀ ≤ 2 := by
      calc
        hammingDist u c₀ = (univ.filter fun j => u j ≠ c₀ j).card := rfl
        _ ≤ ({2, 3} : Finset ℕ).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
          simp only [mem_coe, mem_filter, mem_univ, true_and, u, c₀, Pi.zero_apply] at hj
          have hge : ¬j.val < 2 := by intro hlt; simp [hlt] at hj
          have hlt : j.val < 4 := hdom ▸ j.isLt
          simp only [mem_coe, mem_insert, mem_singleton]
          omega
        _ = 2 := by decide
    have hd₁ : hammingDist u c₁ ≤ 2 := by
      calc
        hammingDist u c₁ = (univ.filter fun j => u j ≠ c₁ j).card := rfl
        _ ≤ ({0, 1} : Finset ℕ).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
          simp only [mem_coe, mem_filter, mem_univ, true_and, u, c₁] at hj
          have hlt : j.val < 2 := by by_contra hge; simp [hge] at hj
          simp only [mem_coe, mem_insert, mem_singleton]
          omega
        _ = 2 := by decide
    let L : Finset (Fin (friParams17.domainSize 1) → ZMod 17) := {c₀, c₁}
    have hL_card : L.card = 2 := Finset.card_pair hne
    have hbound := friSmooth_weightedCurveEscape_lower_bound_of_listCounterexample
      friParams17 0 hbin hka han hnQ hesc u L (Finset.insert_nonempty _ _) fun c hc => by
        simp only [L, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ⟨hc₀_mem, hd₀⟩
        · exact ⟨hc₁_mem, hd₁⟩
    simpa [hdom, hL_card, FRISmoothParams.dim, FRISmoothParams.cumLog, friCumLog] using hbound

end CslibFrontierTests.Foundations.Data.Code.ProximityGap.CritesStewart
