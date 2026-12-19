/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.FRI.ProximityWitness
import CslibFrontier.Crypto.Protocols.LogUp.LassoAndBatch
import CslibFrontier.Crypto.Protocols.Plonk.PermutationArgument
import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir
import CslibFrontierTests.Crypto.KZG
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Non-Vacuity and Soundness-Failure Witnesses for FRI, PLONK, LogUp, and Plookup

External-module finite-field witnesses exercising all four modules:

1. **FRI folding proximity-gap games (`FRI.ProximityWitness`) over `ZMod 17` and `ZMod 1217`**:
   - Over `ZMod 17` (`a = 2, N = 4, k = 1, e = 2, g = 1, ω = 2`, `IsPrimitiveRoot 2 8`): honest
     degree-`< 2` folding completeness (`Game.advantage = 0`), unique-decoding soundness bound
     `4 / 17 < 1`, sharp minimal-degree barrier at degree `a * k = 2`, forged-degree word
     `forgedFoldWord` (degree `a * k + 1 = 3`, Hamming distance `≥ 5 > 2`) with exact uniform
     `Game.advantage = 1 / 17 < 1`, and adversarial challenge `z* = 3` yielding exact
     `Game.advantage = 1`.
   - Over `ZMod 1217` (`a = 2, N = 4, k = 2, B = 4, m_GS = 1, D = 2, g = 1, ω = 239`,
     `IsPrimitiveRoot 239 8`): strictly beyond-unique-decoding (`2 * 3 + 4 = 10 > 8`) non-vacuity
     witness discharging all hypotheses of `friFoldWeightedStepGame_advantage_le_johnson` with
     `johnsonCurveBound 4 1 1 2 1 8 = 1116` and `1116 / 1217 < 1`.
2. **PLONK general `m`-column permutation argument (`Plonk.PermutationArgument`) over `ZMod 17`**:
   - `m = 4` columns, `n = 2` rows, `ω = 16`, disjoint coset shifts `k = ![1, 2, 3, 4]`.
   - Valid witness completeness (`Game.advantage ≤ 8 / 17 < 1`), invalid witness adaptive soundness
     (`Game.advantage ≤ 8 / 17 < 1`), colliding coset-shift witness (`Game.advantage = 1`), and
     dropped boundary-check witness `Z ≡ 0` (`Game.advantage = 1`).
3. **Batched LogUp and subtable-decomposed LogUp (`LogUp.LassoAndBatch`) over `ZMod 17`**:
   - `M = 3`-column batched LogUp valid (`Game.advantage = 0`) and invalid (`4 / 17 < 1` and
     `9 / 17 < 1`) witnesses.
   - Base-4 decomposed `N = 16` subtable-LogUp table (`c = 2`, subtables `[0, 1, 2, 3]`) valid and
     invalid soundness witnesses (`4 / 17 < 1`).
   - Characteristic wraparound (`+ 17` and `17` out-of-table copies) and guard-safe duplicate-table
     `[1, 1]` forged-multiplicity soundness-failure witnesses (`Game.advantage = 1`).
4. **Fiat–Shamir KZG-Plookup ROM (`Plookup.FiatShamir`) over `testPairing` (`ZMod 97`)**:
   - `d = 2`, `ω = 22` (`IsPrimitiveRoot 22 4`), `τ = 3`.
   - Zero-error cached completeness (`fsPlookupKZG_complete_rom_of_cache`, `Game.advantage = 0`),
     empty-cache completeness (`7 / 97 < 1`), `Q = 1` degree-bounded algebraic ROM escape soundness
     (`48 / 97 < 1`), and explicit 3-query weak Fiat–Shamir forgery (`Game.advantage = 1` with
     `plookupKZGExtract = none`).
-/

set_option linter.privateModule false

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.FRI
open Cslib.Crypto.Protocols.Plonk Cslib.Crypto.Protocols.LogUp
open Cslib.Crypto.Protocols.Plookup Cslib.Crypto.Protocols.KZG
open Cslib.Code Cslib.ProbComp Cslib.Probability
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.KZG
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private instance : Fact (Nat.Prime 1217) := ⟨by norm_num⟩

private abbrev p97 : PrimeDesc := ⟨97, by decide⟩

private theorem isPrimitiveRoot_2_zmod17 : IsPrimitiveRoot (2 : ZMod 17) 8 := by
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (2 : ZMod 17) ^ (l % 8) = 1 := by
    have hpow : (2 : ZMod 17) ^ l = ((2 : ZMod 17) ^ 8) ^ (l / 8) * (2 : ZMod 17) ^ (l % 8) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [show (2 : ZMod 17) ^ 8 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow ▸ hl
  have hr : ∀ r : Fin 8, (2 : ZMod 17) ^ r.val = 1 → r.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hr ⟨l % 8, Nat.mod_lt l (by decide)⟩ hmod)

private theorem isPrimitiveRoot_239_zmod1217 : IsPrimitiveRoot (239 : ZMod 1217) 8 := by
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (239 : ZMod 1217) ^ (l % 8) = 1 := by
    have hpow :
        (239 : ZMod 1217) ^ l =
          ((239 : ZMod 1217) ^ 8) ^ (l / 8) * (239 : ZMod 1217) ^ (l % 8) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [show (239 : ZMod 1217) ^ 8 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow ▸ hl
  have hr : ∀ r : Fin 8, (239 : ZMod 1217) ^ r.val = 1 → r.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hr ⟨l % 8, Nat.mod_lt l (by decide)⟩ hmod)

private theorem isPrimitiveRoot_22_zmod97 : IsPrimitiveRoot (22 : ZMod 97) 4 := by
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (22 : ZMod 97) ^ (l % 4) = 1 := by
    have hpow : (22 : ZMod 97) ^ l = ((22 : ZMod 97) ^ 4) ^ (l / 4) * (22 : ZMod 97) ^ (l % 4) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [show (22 : ZMod 97) ^ 4 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow ▸ hl
  have hr : ∀ r : Fin 4, (22 : ZMod 97) ^ r.val = 1 → r.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hr ⟨l % 4, Nat.mod_lt l (by decide)⟩ hmod)

/-! ### Section 1: FRI Folding Proximity-Gap Games and Forged-Degree Witness over `ZMod 17` -/

/-- Honest degree-`< 2` folding completeness, minimal-degree barrier at degree `2`, and
forged-degree (`degree = 3`) soundness/failure witnesses over `ZMod 17` (`a = 2, N = 4, k = 1,
e = 2, ω = 2`, unique-decoding bound `4 / 17 < 1`). -/
example :
    let g : ZMod 17 := 1
    let ω : ZMod 17 := 2
    let pHonest : (ZMod 17)[X] := C 3 + C 5 * X
    let fHonest : Fin (2 * 4) → ZMod 17 := fun i => pHonest.eval (cosetPoint g ω (2 * 4) i)
    let pBarrier : (ZMod 17)[X] := X ^ 2 + 1
    let fForged : Fin (2 * 4) → ZMod 17 := forgedFoldWord g ω 2 4 1 3
    Game.advantage (friFoldStepGame g ω 2 4 1 2 fHonest) (PMF.pure true) = 0 ∧
      (∀ z : ZMod 17, foldWord g ω (fun i => pBarrier.eval (cosetPoint g ω (2 * 4) i)) z ∉
        reedSolomon (cosetPoint (g ^ 2) (ω ^ 2) 4) 1) ∧
      fForged ∉ reedSolomon (cosetPoint g ω (2 * 4)) (2 * 1) ∧
      Game.advantage (friFoldStepGame g ω 2 4 1 2 fForged) (PMF.pure false) = (17 : ℝ≥0)⁻¹ ∧
      Game.advantage (friFoldStepGame g ω 2 4 1 2 fForged) (PMF.pure false) ≤
        (((2 - 1) * 4 : ℕ) : ℝ≥0) / (17 : ℝ≥0) ∧
      (((2 - 1) * 4 : ℕ) : ℝ≥0) / (17 : ℝ≥0) < 1 ∧
      Game.advantage (friFoldStepGameWith g ω 2 4 1 2 fForged (PMF.pure 3))
        (PMF.pure false) = 1 := by
  intro g ω pHonest fHonest pBarrier fForged
  have hg : g ≠ 0 := by decide
  have ha : ((2 : ℕ) : ZMod 17) ≠ 0 := by decide
  have hω : IsPrimitiveRoot ω (2 * 4) := isPrimitiveRoot_2_zmod17
  have hmem : fHonest ∈ reedSolomon (cosetPoint g ω (2 * 4)) (2 * 1) := by
    refine ⟨pHonest, ?_, rfl⟩
    have hdeg : pHonest.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    exact Polynomial.mem_degreeLT.mpr
      (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
  have hcomp := friFoldStepGame_advantage_pure_true_of_mem (e := 2) hg ha (by omega) hω hmem
  have hbar_ne : pBarrier ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : ZMod 17)) h0
    simp [pBarrier] at h1
  have hbar_deg : pBarrier.natDegree = 2 * 1 := by
    have : pBarrier = X ^ 2 + C 1 := by simp [pBarrier]
    rw [this, Polynomial.natDegree_X_pow_add_C]
  have hbar := not_foldWord_mem_reedSolomon_of_natDegree_eq_mul (a := 2) (N := 4) (k := 1)
    hg ha (by omega) hω (by omega) hbar_ne hbar_deg
  have hnotmem := forgedFoldWord_not_mem_reedSolomon (a := 2) (N := 4) (k := 1)
    hg hω (by omega) (3 : ZMod 17)
  have hfar : ∀ c ∈ reedSolomon (cosetPoint g ω (2 * 4)) (2 * 1), 2 < hammingDist fForged c := by
    intro c hc
    have hge := forgedFoldWord_hammingDist_ge (a := 2) (N := 4) (k := 1)
      hg hω (3 : ZMod 17) hc
    dsimp only [fForged]
    omega
  have huniq_bd := friFoldStepGame_advantage_le_unique (a := 2) (N := 4) (k := 1) (e := 2)
    hg ha (by omega) hω (by omega) hfar
  rw [ZMod.card 17] at huniq_bd
  have hexact := friFoldStepGame_forgedFoldWord_advantage_eq_inv_card (a := 2) (N := 4) (k := 1)
    (e := 2) hg (by omega) ha (by omega) hω (by omega) (3 : ZMod 17)
  rw [ZMod.card 17] at hexact
  have hforge := friFoldStepGameWith_forgedFoldWord_advantage_eq_one (a := 2) (N := 4) (k := 1)
    (e := 2) hg (by omega) ha (by omega) hω (3 : ZMod 17)
  refine ⟨hcomp, hbar, hnotmem, hexact, huniq_bd, ?_, hforge⟩
  norm_num

/-- Concrete strictly-beyond-unique-decoding (`2 * 3 + 4 = 10 > 8`) non-vacuity witness for
`friFoldWeightedStepGame_advantage_le_johnson` over `ZMod 1217` (`a = 2, N = 4, k = 2, m_GS = 1,
D = 2, M₀ = 1, W = 1, W_tot = 8, B = 4, ω = 239`): discharges all hypotheses simultaneously and
certifies `johnsonCurveBound 4 1 1 2 1 8 / 1217 = 1116 / 1217 < 1`. -/
example :
    let g : ZMod 1217 := 1
    let ω : ZMod 1217 := 239
    let W : Fin (2 * 4) → ℕ := fun _ => 1
    let fFar : Fin (2 * 4) → ZMod 1217 :=
      fun i => ((X : (ZMod 1217)[X]) ^ 4).eval (cosetPoint g ω (2 * 4) i)
    ¬ (2 * (2 * 4 - 4 - 1) + 2 * 2 ≤ 2 * 4) ∧
      Game.advantage (friFoldWeightedStepGame g ω 2 4 2 4 W fFar) (PMF.pure false) ≤
        (1116 : ℝ≥0) / (1217 : ℝ≥0) ∧
      ((1116 : ℝ≥0) / (1217 : ℝ≥0) < 1) := by
  intro g ω W fFar
  have hg : g ≠ 0 := by decide
  have ha : ((2 : ℕ) : ZMod 1217) ≠ 0 := by decide
  have hω : IsPrimitiveRoot ω (2 * 4) := isPrimitiveRoot_239_zmod1217
  have hinj : Function.Injective (cosetPoint g ω (2 * 4)) := by
    intro i j hij
    have hpow : ω ^ i.val = ω ^ j.val := mul_left_cancel₀ hg hij
    exact Fin.ext (hω.pow_inj i.isLt j.isLt hpow)
  have hfar : ∀ c ∈ reedSolomon (cosetPoint g ω (2 * 4)) (2 * 2),
      (∑ i ∈ Finset.univ.filter (fun i => fFar i = c i), W i) ≤ 4 := by
    rintro c ⟨p, hp, rfl⟩
    have hlt : p.natDegree < 4 := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · exact Nat.cast_lt.mp
          ((Polynomial.degree_eq_natDegree hp0).symm.trans_lt (Polynomial.mem_degreeLT.mp hp))
    have hne : (X : (ZMod 1217)[X]) ^ 4 ≠ p := fun heq => by
      have hd : ((X : (ZMod 1217)[X]) ^ 4).natDegree = p.natDegree := congrArg natDegree heq
      rw [natDegree_X_pow] at hd
      omega
    have hcard : (Finset.univ.filter fun i : Fin (2 * 4) =>
        ((X : (ZMod 1217)[X]) ^ 4).eval (cosetPoint g ω (2 * 4) i) =
          p.eval (cosetPoint g ω (2 * 4) i)).card ≤ 4 :=
      Cslib.Code.card_filter_eval_eq_eval_le hinj (by rw [natDegree_X_pow]) hlt.le hne
    simpa [W, fFar] using hcard
  have hbd := friFoldWeightedStepGame_advantage_le_johnson (a := 2) (N := 4) (k := 2)
    (m_GS := 1) (D := 2) (M₀ := 1) (W_tot := 8) (B := 4)
    hg ha (by decide) hω (by decide) (by decide) (by decide)
    (fun _ => le_rfl) (by decide) (by decide) (by decide) (by decide) hfar
  rw [ZMod.card 1217] at hbd
  have hcb : ProximityGap.johnsonCurveBound 4 1 (2 - 1) 2 (2 - 1) 8 = 1116 := by decide
  rw [hcb] at hbd
  refine ⟨by decide, by simpa using hbd, by norm_num⟩

/-! ### Section 2: PLONK General `m = 4`-Column Permutation Argument over `ZMod 17` -/

/-- Concrete `m = 4`-column PLONK permutation argument over `ZMod 17` (`n = 2`, `ω = 16`, disjoint
coset shifts `k = ![1, 2, 3, 4]`): valid completeness (`≤ 8 / 17 < 1`), invalid adaptive soundness
(`≤ 8 / 17 < 1`), colliding coset-shift forgery (`Game.advantage = 1`), and dropped boundary-check
forgery (`Z ≡ 0`, `Game.advantage = 1`). -/
example :
    let ω : ZMod 17 := 16
    let k : Fin 4 → ZMod 17 := ![1, 2, 3, 4]
    let kColl : Fin 4 → ZMod 17 := ![1, 1, 3, 4]
    let σ : Equiv.Perm (Fin 4 × Fin 2) :=
      Equiv.swap ((0 : Fin 4), (0 : Fin 2)) ((3 : Fin 4), (1 : Fin 2)) *
        Equiv.swap ((1 : Fin 4), (0 : Fin 2)) ((2 : Fin 4), (1 : Fin 2))
    let wGood : Fin 4 × Fin 2 → ZMod 17 := fun p =>
      if p = (0, 0) ∨ p = (3, 1) then 5 else if p = (1, 0) ∨ p = (2, 1) then 9 else 2
    let wBad : Fin 4 × Fin 2 → ZMod 17 := fun p =>
      if p = (3, 1) then 6 else wGood p
    DisjointCosetShifts (n := 2) k ω ∧
      Game.advantage (permArgGame k ω σ wGood (permArgGrandProd k ω σ wGood)) (PMF.pure true) ≤
        (8 : ℝ≥0) / 17 ∧
      (∀ ZStrat, Game.advantage (permArgGame k ω σ wBad ZStrat) (PMF.pure false) ≤
        (8 : ℝ≥0) / 17) ∧
      ((8 : ℝ≥0) / 17 < 1) ∧
      (∃ (σC : Equiv.Perm (Fin 4 × Fin 2)) (wC : Fin 4 × Fin 2 → ZMod 17),
        ¬ PermArgCopySat σC wC ∧
        Game.advantage (permArgGame kColl ω σC wC (fun _ _ _ => 1)) (PMF.pure false) = 1) ∧
      Game.advantage (permArgStepOnlyGame k ω σ wBad (fun _ _ _ => 0)) (PMF.pure false) = 1 := by
  intro ω k kColl σ wGood wBad
  have hdisj : DisjointCosetShifts (n := 2) k ω := by
    intro i₁ i₂ a₁ a₂ heq
    revert i₁ i₂ a₁ a₂ heq
    decide
  have hgood : PermArgCopySat σ wGood := by
    intro p
    fin_cases p <;> decide
  have hbad : ¬ PermArgCopySat σ wBad := by
    intro h
    have h0 := h (0, 0)
    revert h0
    decide
  have hcomp := permArg_complete_advantage_le k ω σ wGood hgood
  rw [ZMod.card 17] at hcomp
  have hsound := fun ZStrat => permArg_sound_advantage_le k ω σ wBad hdisj hbad ZStrat
  have hcoll := permArg_forged_collidingShifts_advantage_eq_one (n := 2) kColl ω
    (i₁ := (0 : Fin 4)) (i₂ := (1 : Fin 4)) (by decide) (by decide)
  have hzero := permArg_forged_zeroAcc_advantage_eq_one k ω σ wBad
  refine ⟨hdisj, by simpa using hcomp, ?_, by norm_num, ⟨_, _, hcoll.1, hcoll.2⟩, hzero⟩
  intro ZStrat
  have hs := hsound ZStrat
  rw [ZMod.card 17] at hs
  simpa using hs

/-! ### Section 3: Batched LogUp, Subtable-Decomposed LogUp, and Forged Multiplicities -/

/-- Concrete `M = 3`-column Batched LogUp valid (`Game.advantage = 0`) and invalid (`≤ 4/17 < 1`
and `≤ 9/17 < 1`) witnesses plus characteristic-wraparound and guard-safe duplicate-table
forged-multiplicity witnesses (`Game.advantage = 1`) over `ZMod 17`. -/
example :
    let t : List (ZMod 17) := [1, 2, 5, 9]
    let fGood : Fin 3 → List (ZMod 17) := ![[1, 5], [2, 1], [9, 5]]
    let mGood : Fin t.length → ℕ := ![2, 1, 2, 1]
    let fBad : Fin 3 → List (ZMod 17) := ![[1, 7], [2, 1], [9, 5]]
    Game.advantage (batchLogUpEvalGame 17 fGood t mGood) (PMF.pure true) = 0 ∧
      Game.advantage (batchLogUpGame 17 fBad t mGood) (PMF.pure false) ≤ (4 : ℝ≥0) / 17 ∧
      Game.advantage (batchLogUpEvalGame 17 fBad t mGood) (PMF.pure false) ≤ (9 : ℝ≥0) / 17 ∧
      ((9 : ℝ≥0) / 17 < 1) ∧
      (∃ mWrap : Fin t.length → ℕ,
        mWrap ⟨0, by decide⟩ ≠ (∑ i : Fin 3, (fGood i).count (t[0]'(by decide))) ∧
        Game.advantage (batchLogUpEvalGame 17 fGood t mWrap) (PMF.pure false) = 1) ∧
      (∃ fOut : Fin 3 → List (ZMod 17),
        (∃ i, ∃ y ∈ fOut i, y ∉ ([] : List (ZMod 17))) ∧
        Game.advantage (batchLogUpEvalGame 17 fOut [] Fin.elim0) (PMF.pure false) = 1) ∧
      (let fDup : Fin 1 → List (ZMod 17) := fun _ => [1]
       let tDup : List (ZMod 17) := [1, 1]
       let mDup : Fin tDup.length → ℕ := fun j => if j.val = 0 then 0 else 1
       Game.advantage (batchLogUpEvalGame 17 fDup tDup mDup) (PMF.pure false) = 1) := by
  intro t fGood mGood fBad
  have ht : t.Nodup := by decide
  have hmemGood : ∀ i : Fin 3, ∀ x ∈ fGood i, x ∈ t := by decide
  have hmGood : ∀ j : Fin t.length, mGood j = ∑ i : Fin 3, (fGood i).count t[j] := by
    intro j
    fin_cases j <;> decide
  have hcomp := batchLogUpEvalGame_complete_advantage_eq_zero (q := 17) ht hmemGood hmGood
  have hlenBad : (∑ i : Fin 3, (fBad i).length) < 17 := by decide
  have hmLt : ∀ j : Fin t.length, mGood j < 17 := by
    intro j
    fin_cases j <;> decide
  have hinvBad : (∃ i : Fin 3, ∃ x ∈ fBad i, x ∉ t) ∨
      (∃ j : Fin t.length, mGood j ≠ ∑ i : Fin 3, (fBad i).count t[j]) :=
    Or.inl ⟨0, 7, by decide, by decide⟩
  have hs1 := batchLogUpGame_sound_advantage_le (q := 17) ht hlenBad hmLt hinvBad
  have hs2 := batchLogUpEvalGame_sound_advantage_le (q := 17) ht hlenBad hmLt hinvBad
  have hcard :
      (Finset.univ.biUnion (fun i : Fin 3 => (fBad i).toFinset) ∪ t.toFinset).card = 5 := by
    decide
  rw [hcard] at hs1 hs2
  have hwrap := batchLogUp_forgedMult_wraparound_advantage_eq_one (q := 17) ht hmemGood hmGood
    ⟨0, by decide⟩
  have hout := batchLogUp_forgedOutOfTable_wraparound_advantage_eq_one (q := 17) (M := 3)
    (7 : ZMod 17)
  have hdup := batchLogUp_dupTable_forgedMult_guardSafe_advantage_eq_one (q := 17) (1 : ZMod 17)
  refine ⟨hcomp, by simpa using hs1, by simpa using hs2, by norm_num,
    ⟨_, hwrap.1, hwrap.2.2⟩, ⟨_, hout.1, hout.2.2⟩, hdup.2.2.2.2⟩

/-- Concrete base-4 subtable-decomposed LogUp table (`N = 16`, `c = 2`, subtables `[0, 1, 2, 3]`)
over `ZMod 17`: valid witness completeness (`≤ 4 / 17 < 1`) and invalid witness (`16 ∉ {0..15}`)
soundness (`≤ 4 / 17 < 1`). -/
example :
    let spec : SubtableDecompSpec 17 2 16 := {
      virtualTable := fun x => (x.val : ZMod 17)
      subtables := fun _ => [0, 1, 2, 3]
      combine := fun u => u 0 + 4 * u 1
      subtables_nodup := fun k => by fin_cases k <;> decide
      soundDecomp := by
        intro u hu
        have h0 : u 0 ∈ ([0, 1, 2, 3] : List (ZMod 17)) := hu 0
        have h1 : u 1 ∈ ([0, 1, 2, 3] : List (ZMod 17)) := hu 1
        have hdec : ∀ a b : ZMod 17, a ∈ ([0, 1, 2, 3] : List (ZMod 17)) →
            b ∈ ([0, 1, 2, 3] : List (ZMod 17)) →
            ∃ x : Fin 16, (x.val : ZMod 17) = a + 4 * b := by decide
        exact hdec (u 0) (u 1) h0 h1
    }
    let wGood : Fin 4 → ZMod 17 := ![0, 5, 11, 15]
    let subGood : Fin 2 → Fin 4 → ZMod 17 := ![![0, 1, 3, 3], ![0, 1, 2, 3]]
    let wBad : Fin 4 → ZMod 17 := ![0, 5, 16, 15]
    let subBad : Fin 2 → Fin 4 → ZMod 17 := ![![0, 1, 0, 3], ![0, 1, 4, 3]]
    let multsBad : ∀ k : Fin 2, Fin (spec.subtables k).length → ℕ := fun _ _ => 1
    Game.advantage (subtableLogUpGame spec wGood subGood
        (fun k j => (List.ofFn (subGood k)).count (spec.subtables k)[j])) (PMF.pure true) ≤
        (4 : ℝ≥0) / 17 ∧
      Game.advantage (subtableLogUpGame spec wBad subBad multsBad) (PMF.pure false) ≤
        (4 : ℝ≥0) / 17 ∧
      ((4 : ℝ≥0) / 17 < 1) := by
  intro spec wGood subGood wBad subBad multsBad
  have hcombGood : ∀ r : Fin 4, wGood r = spec.combine (fun k => subGood k r) := by
    intro r
    fin_cases r <;> decide
  have hmemGood : ∀ k : Fin 2, ∀ r : Fin 4, subGood k r ∈ spec.subtables k := by
    intro k r
    fin_cases k <;> fin_cases r <;> decide
  have hcomp := subtableLogUpGame_complete_advantage_le spec wGood subGood hcombGood hmemGood
  have hcardGood : (Finset.univ.biUnion fun k : Fin 2 => (spec.subtables k).toFinset).card = 4 := by
    decide
  rw [hcardGood] at hcomp
  have hinvBad : ∃ r : Fin 4, wBad r ∉ Set.range spec.virtualTable := by
    refine ⟨2, ?_⟩
    rintro ⟨x, hx⟩
    revert x hx
    decide
  have hmBad : ∀ k : Fin 2, ∀ j : Fin (spec.subtables k).length, multsBad k j < 17 := by
    intro k j
    simp [multsBad]
  have hsound := subtableLogUpGame_sound_advantage_le spec wBad subBad multsBad (by decide) hmBad
    hinvBad
  have hsupBad : (Finset.univ.sup fun k : Fin 2 =>
      ((List.ofFn (subBad k)).toFinset ∪ (spec.subtables k).toFinset).card) = 5 := by
    decide
  rw [hsupBad] at hsound
  refine ⟨by simpa using hcomp, by simpa using hsound, by norm_num⟩

/-! ### Section 4: Fiat–Shamir KZG-Plookup ROM and Weak-FS Attack over `testPairing` (`ZMod 97`) -/

/-- Concrete Fiat–Shamir KZG-Plookup completeness witnesses over `testPairing` (`p = 97, d = 2,
ω = 22, τ = 3`): zero-error cached completeness (`fsPlookupKZG_complete_rom_of_cache`) and
empty-cache completeness (`≤ 7 / 97 < 1`). -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let f : Fin 3 → ZMod 97 := ![1, 3, 2]
    (∃ (s : Fin ((2 + 1) + 2 + 2) → ZMod 97)
        (cache : List (FSPlookupQuery (ZMod 97) (ZMod 97) × (ZMod 97 × ZMod 97))),
      Game.advantage
        (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) (3 : ZMod 97)
          ω f t s cache)
        (PMF.pure true) = 0) ∧
      (∃ s : Fin ((2 + 1) + 2 + 2) → ZMod 97,
        Game.advantage
          (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) (3 : ZMod 97)
            ω f t s [])
          (PMF.pure true) ≤ (7 : ℝ≥0) / 97) ∧
      ((7 : ℝ≥0) / 97 < 1) := by
  intro ω t f
  have hω : IsPrimitiveRoot ω (2 + 2) := isPrimitiveRoot_22_zmod97
  have hf : ∀ i : Fin 3, f i ∈ Set.range t := by
    intro i
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  obtain ⟨sC, hsC⟩ := fsPlookupKZG_complete_rom_of_cache (P := testPairing) (desc := p97)
    (tSrs := 6) (3 : ZMod 97) hω (by decide) hf
  have hcached : ∃ (s : Fin ((2 + 1) + 2 + 2) → ZMod 97)
      (cache : List (FSPlookupQuery (ZMod 97) (ZMod 97) × (ZMod 97 × ZMod 97))),
      Game.advantage
        (fsPlookupKZGCompleteGame (P := testPairing) (desc := p97) (tSrs := 6) (3 : ZMod 97)
          ω f t s cache)
        (PMF.pure true) = 0 := by
    let bad : Finset (ZMod 97) :=
      (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₁ sC k.castSucc)) ∪
        (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₂ sC k.castSucc))
    have hlt : bad.card < (Finset.univ : Finset (ZMod 97)).card := by
      have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_univ, Fintype.card_fin]
      have h1 : (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₁ sC k.castSucc)).card ≤ 3 :=
        Finset.card_image_le.trans h3.le
      have h2 : (Finset.univ.image fun k : Fin 3 => -(plookupSplitH₂ sC k.castSucc)).card ≤ 3 :=
        Finset.card_image_le.trans h3.le
      have hle : bad.card ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
      have huniv : (Finset.univ : Finset (ZMod 97)).card = 97 := by
        rw [Finset.card_univ, ZMod.card]
      omega
    obtain ⟨γ, _, hγ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hden : ∀ k : Fin 3, plookupDen (plookupSplitH₁ sC) (plookupSplitH₂ sC) 0 γ k ≠ 0 := by
      intro k hk
      simp only [plookupDen, add_zero, mul_one, zero_mul] at hk
      rcases mul_eq_zero.mp hk with h1 | h2
      · exact hγ_not (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h1).symm⟩))
      · exact hγ_not (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h2).symm⟩))
    let srs6 := KZGSRS.setup testPairing p97 6 (3 : ZMod 97)
    let q1 : FSPlookupQuery (testPairing.G₀.Carrier p97) (ZMod (testPairing.G₀.order p97)) :=
      .round1 (kzgCommit srs6 (plookupInterp 2 ω t))
        (kzgCommit srs6 (plookupInterp 2 ω (Fin.snoc f 0)))
        (kzgCommit srs6 (plookupInterp 2 ω (plookupSplitH₁ sC)))
        (kzgCommit srs6 (plookupInterp 2 ω (plookupSplitH₂ sC)))
    exact ⟨sC, [(q1, (0, γ))], hsC [(q1, (0, γ))] (0, γ) (by simp [q1, srs6]) hden⟩
  obtain ⟨s, hs⟩ := fsPlookupKZG_complete_rom_advantage_le (P := testPairing) (desc := p97)
    (tSrs := 6) (3 : ZMod 97) hω (by decide) hf
  exact ⟨hcached, ⟨s, by simpa [testPairing, primeFields] using hs⟩, by norm_num⟩

/-- Concrete Fiat–Shamir KZG-Plookup soundness and weak-FS attack witnesses over `testPairing`
(`p = 97, d = 2, ω = 22, τ = 3`): `Q = 1` degree-bounded algebraic ROM escape soundness
(`≤ 48 / 97 < 1`) and explicit 3-query weak Fiat–Shamir forgery (`Game.advantage = 1` with
`plookupKZGExtract = none`). -/
example :
    let ω : ZMod 97 := 22
    let t : Fin 4 → ZMod 97 := ![1, 2, 3, 4]
    let srs3 := KZGSRS.setup testPairing p97 3 (3 : ZMod 97)
    (∀ (prover : ProbOracleComp (FSPlookupAlgROSpec 3 (ZMod 97))
          (FSPlookupAlgProof 3 (ZMod 97) (ZMod 97))),
        prover.IsQueryBounded 1 →
        Game.advantage
          (fsPlookupKZGEscapeGame (P := testPairing) (desc := p97) (tSrs := 3) (3 : ZMod 97)
            ω t prover)
          (PMF.pure false) ≤ (48 : ℝ≥0) / 97) ∧
      ((48 : ℝ≥0) / 97 < 1) ∧
      ((weakFSForgeProver srs3 (by decide) (by decide) ω t (5 : ZMod 97)).IsQueryBounded 3 ∧
        Game.advantage
          (weakFSPlookupKZGCheatGame (P := testPairing) (desc := p97) (tSrs := 3) (3 : ZMod 97)
            ω t (weakFSForgeProver srs3 (by decide) (by decide) ω t (5 : ZMod 97)))
          (PMF.pure false) = 1) := by
  intro ω t srs3
  have hω : IsPrimitiveRoot ω (2 + 2) := isPrimitiveRoot_22_zmod97
  have hyBad : (5 : ZMod 97) ∉ Set.range t := by
    rintro ⟨x, hx⟩
    revert x hx
    decide
  have hweak := weakFSPlookupKZG_forge_advantage_eq_one (P := testPairing) (desc := p97)
    (tSrs := 3) (3 : ZMod 97) (by decide) hω (by decide) t hyBad
  refine ⟨?_, by norm_num, hweak⟩
  intro prover hQ
  have hesc := fsPlookupKZGEscapeGame_advantage_le (P := testPairing) (desc := p97) (tSrs := 3)
    (3 : ZMod 97) hω (by decide) t hQ
  refine hesc.trans_eq ?_
  norm_num [testPairing, primeFields]
