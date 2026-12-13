/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Plonk
import CslibFrontierTests.Crypto.KZG
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses for PLONK Univariate PIOP and KZG Compilation

External-module tests for `CslibFrontier.Crypto.Protocols.Plonk` (compiled without `import all`):

1. **Concrete 2-gate circuit witness over `ZMod 13` (`testPairing`, `n = 4`, `ω = 5`, `tSrs = 12`,
   `τ = 2`)**: verifies `IsPrimitiveRoot 5 4`, injectivity of coset tags `k = ![1, 2, 4]`,
   nontrivial copy permutation `σ`, `PlonkSat C w`, a copy-only violation `PlonkGateSat C wBadCopy ∧
   ¬ PlonkCopySat C wBadCopy`, `plonkPIOP_complete`, and `plonkKZG_complete` at nonzero challenge
   `ch = ⟨1, 3, 3, 6⟩` (`β = 1 ≠ 0`).
2. **Concrete `< 1` soundness witness over `ZMod 37` (`n = 4`, `ω = 6`, `k = ![1, 2, 3]`)**:
   instantiates `plonkPIOP_sound_le` (`30 / 37 < 1`) and `plonkKZG_escape_prob_le` (`31 / 37 < 1`)
   on an unsatisfiable witness against a concrete 4-gate circuit.
3. **Concrete forged-opening trapdoor extraction and tampered-proof rejection**: constructs a
   verifying proof with forged `Z(0) = 1` against the zero polynomial commitment at `p = 13, τ = 2`
   and confirms that `plonkKZGExtract` extracts the shifted trapdoor `(0, 2⁻¹ • g₀)`, alongside a
   tampered proof rejected by `plonkKZGVerify`.
-/

set_option linter.privateModule false

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.KZG
open Cslib.Crypto.Protocols.PolynomialIOP Cslib.Crypto.Protocols.Plonk
open Cslib.Probability CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.KZG
open scoped ENNReal

private abbrev p13 : PrimeDesc := ⟨13, by decide⟩
private abbrev p37 : PrimeDesc := ⟨37, by decide⟩

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem isPrimitiveRoot_5_zmod13 : IsPrimitiveRoot (5 : ZMod 13) 4 := by
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (5 : ZMod 13) ^ (l % 4) = 1 := by
    have hpow : (5 : ZMod 13) ^ l = ((5 : ZMod 13) ^ 4) ^ (l / 4) * (5 : ZMod 13) ^ (l % 4) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [show (5 : ZMod 13) ^ 4 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow ▸ hl
  have hr : ∀ r : Fin 4, (5 : ZMod 13) ^ r.val = 1 → r.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hr ⟨l % 4, Nat.mod_lt l (by decide)⟩ hmod)

private theorem isPrimitiveRoot_6_zmod37 : IsPrimitiveRoot (6 : ZMod 37) 4 := by
  refine ⟨by decide, fun l hl => ?_⟩
  have hmod : (6 : ZMod 37) ^ (l % 4) = 1 := by
    have hpow : (6 : ZMod 37) ^ l = ((6 : ZMod 37) ^ 4) ^ (l / 4) * (6 : ZMod 37) ^ (l % 4) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [show (6 : ZMod 37) ^ 4 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow ▸ hl
  have hr : ∀ r : Fin 4, (6 : ZMod 37) ^ r.val = 1 → r.val = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hr ⟨l % 4, Nat.mod_lt l (by decide)⟩ hmod)

/-- Concrete 2-gate PLONK circuit `(x + y) * x = z` padded to `n = 4` over `ZMod 13` with
`ω = 5`, disjoint coset shifts `k = ![1, 2, 4]`, nontrivial copy permutation
`σ = swap (2, 0) (0, 1) * swap (0, 0) (1, 1)`, witness `x = 3, y = 4, z = 8`, nonzero challenge
`β = 1`, and a copy-only failing witness `wBadCopy`. -/
example :
    let ω : ZMod 13 := 5
    let k : Fin 3 → ZMod 13 := ![1, 2, 4]
    let σ : Equiv.Perm (Fin 3 × Fin 4) :=
      Equiv.swap (2, 0) (0, 1) * Equiv.swap (0, 0) (1, 1)
    let C : PlonkCircuit (ZMod 13) 4 :=
      { qL := ![1, 0, 0, 0], qR := ![1, 0, 0, 0], qO := ![-1, -1, 0, 0]
        qM := ![0, 1, 0, 0], qC := ![0, 0, 0, 0], σ := σ }
    let w : PlonkWitness (ZMod 13) 4 :=
      { a := ![3, 7, 0, 0], b := ![4, 3, 0, 0], c := ![7, 8, 0, 0] }
    let wBadCopy : PlonkWitness (ZMod 13) 4 :=
      { a := ![3, 2, 0, 0], b := ![4, 5, 0, 0], c := ![7, 10, 0, 0] }
    let srs := KZGSRS.setup testPairing p13 12 (2 : ZMod 13)
    let ch : GrandProdChallenges (ZMod 13) := ⟨1, 3, 3, 6⟩
    IsPrimitiveRoot ω 4 ∧ Function.Injective (tag (n := 4) k ω) ∧ C.σ (2, 0) ≠ (2, 0) ∧
      PlonkSat C w ∧ PlonkGateSat C wBadCopy ∧ ¬ PlonkCopySat C wBadCopy ∧
      ((X ^ 4 - 1) ∣
        plonkAggPoly C k ω (subgroupInterp 4 ω w.a) (subgroupInterp 4 ω w.b)
          (subgroupInterp 4 ω w.c) (plonkGrandProd k ω C.σ w ch.β ch.γ) ch.β ch.γ ch.α) ∧
      plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω (plonkKZGPreprocess srs C k ω)
        (plonkKZGProve srs C k ω w ch (fun _ => 1)) ch (fun _ => 1) = true := by
  intro ω k σ C w wBadCopy srs ch
  have hω : IsPrimitiveRoot ω 4 := isPrimitiveRoot_5_zmod13
  have hinj : Function.Injective (tag (n := 4) k ω) := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> first | rfl | exact absurd hpq (by decide)
  have hσ_nt : C.σ (2, 0) ≠ (2, 0) := by decide
  have hgate : PlonkGateSat C w := by decide
  have hcopy : PlonkCopySat C w := by decide
  have hbad_gate : PlonkGateSat C wBadCopy := by decide
  have hbad_copy : ¬ PlonkCopySat C wBadCopy := by decide
  have hden : ∀ p : Fin 3 × Fin 4, wireVal w p + ch.β * tag k ω (C.σ p) + ch.γ ≠ 0 := by decide
  have hpiop := (plonkPIOP_complete C k hω w hgate hcopy ch.β ch.γ ch.α hden).1
  have hkzg := plonkKZG_complete (P := testPairing) (desc := p13) (tSrs := 12) (by decide)
    (2 : ZMod 13) C k hω w hgate hcopy ch (fun _ => 1) hden
  exact ⟨hω, hinj, hσ_nt, ⟨hgate, hcopy⟩, hbad_gate, hbad_copy, hpiop, hkzg⟩

/-- Non-vacuous `< 1` soundness witness over `ZMod 37` (`n = 4`, `ω = 6`, `k = ![1, 2, 3]`):
the PIOP bound `30 / 37` and KZG escape bound `31 / 37` are both strictly less than `1`. -/
example :
    let ω : ZMod 37 := 6
    let k : Fin 3 → ZMod 37 := ![1, 2, 3]
    let C : PlonkCircuit (ZMod 37) 4 :=
      { qL := ![0, 0, 0, 0], qR := ![0, 0, 0, 0], qO := ![0, 0, 0, 0]
        qM := ![0, 0, 0, 0], qC := ![1, 0, 0, 0], σ := Equiv.refl _ }
    let srs := KZGSRS.setup testPairing p37 12 (2 : ZMod 37)
    let pf0 : PlonkKZGProof (ZMod 37) (ZMod 37) :=
      { comA := kzgCommit srs 0, comB := kzgCommit srs 0, comC := kzgCommit srs 0
        comZ := kzgCommit srs 0, comT := kzgCommit srs 0
        evalA := 0, evalB := 0, evalC := 0, evalZ := 0, evalT := 0
        evalQL := 0, evalQR := 0, evalQM := 0, evalQO := 0, evalQC := 0
        evalSσ := fun _ => 0, evalZω := 0, πζ := 0, πZω := 0 }
    (PMF.uniformOfFintype (GrandProdChallenges (ZMod 37))).toOuterMeasure
        {ch | plonkPIOPVerify C k ω 0 0 0 0 0 ch = true} < 1 ∧
      (PMF.uniformOfFintype (GrandProdChallenges (ZMod 37) × (Fin 13 → ZMod 37))).toOuterMeasure
        {x | plonkKZGEscape (P := testPairing) (desc := p37) (tSrs := 12) (2 : ZMod 37) C k ω
          0 0 0 (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => pf0) (fun _ _ => 0) x} < 1 := by
  intro ω k C srs pf0
  have hω : IsPrimitiveRoot ω 4 := isPrimitiveRoot_6_zmod37
  have hinj : Function.Injective (tag (n := 4) k ω) := fun p q hpq => by
    fin_cases p <;> fin_cases q <;> first | rfl | exact absurd hpq (by decide)
  have hunsat : ¬ PlonkSat C
      ⟨fun i => (0 : (ZMod 37)[X]).eval (subgroupNodes 4 ω i),
        fun i => (0 : (ZMod 37)[X]).eval (subgroupNodes 4 ω i),
        fun i => (0 : (ZMod 37)[X]).eval (subgroupNodes 4 ω i)⟩ := by
    rintro ⟨hgate, _⟩
    have h0 := hgate 0
    simp [C] at h0
  have hpiop := plonkPIOP_sound_le C k hω hinj 0 0 0 (by simp) (by simp) (by simp)
    (fun _ _ => 0) (fun _ _ => by simp) (fun _ _ _ => 0) (fun _ _ _ => by simp) hunsat
  have hkzg := plonkKZG_escape_prob_le (P := testPairing) (desc := p37) (tSrs := 12) (by decide)
    (2 : ZMod 37) C k hω hinj 0 0 0 (by simp) (by simp) (by simp)
    (fun _ _ => 0) (fun _ _ => by simp) (fun _ _ _ => 0) (fun _ _ _ => by simp)
    (fun _ => pf0) (fun _ _ => 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hunsat
  have hlt30 : ((30 : ℕ) : ℝ≥0∞) / (37 : ℕ) < 1 :=
    (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 37))).mpr (by
      rw [one_mul]; exact_mod_cast (by decide : 30 < 37))
  have hlt31 : ((31 : ℕ) : ℝ≥0∞) / (37 : ℕ) < 1 :=
    (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 37))).mpr (by
      rw [one_mul]; exact_mod_cast (by decide : 31 < 37))
  exact ⟨lt_of_le_of_lt (by simpa [ZMod.card] using hpiop) hlt30,
    lt_of_le_of_lt (by simpa [p37] using hkzg) hlt31⟩

/-- Concrete forged-opening shifted-trapdoor extraction witness and tampered-proof rejection at
`p = 13, τ = 2`: forging `evalZω = 1` against `kzgCommit srs 0` at `ζ = 0` with
`πZω = -(2 : ZMod 13)⁻¹ • g₀` passes `plonkKZGVerify` and makes `plonkKZGExtract` return
`some (0, 2⁻¹ • g₀)`, while tampering `evalT := 1` causes `plonkKZGVerify` to reject. -/
example :
    let ω : ZMod 13 := 5
    let k : Fin 3 → ZMod 13 := ![1, 2, 4]
    let C : PlonkCircuit (ZMod 13) 4 :=
      { qL := fun _ => 0, qR := fun _ => 0, qO := fun _ => 0
        qM := fun _ => 0, qC := fun _ => 0, σ := Equiv.refl _ }
    let srs := KZGSRS.setup testPairing p13 12 (2 : ZMod 13)
    let g0 := testPairing.G₀.generator p13
    let pf : PlonkKZGProof (ZMod 13) (testPairing.G₀.Carrier p13) :=
      { comA := 0, comB := 0, comC := 0, comZ := 0, comT := 0
        evalA := 0, evalB := 0, evalC := 0, evalZ := 0, evalT := 0
        evalQL := 0, evalQR := 0, evalQM := 0, evalQO := 0, evalQC := 0
        evalSσ := fun _ => 0, evalZω := 1, πζ := 0, πZω := -(2 : ZMod 13)⁻¹ • g0 }
    let pfBad := { pf with evalT := 1 }
    plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω (plonkKZGPreprocess srs C k ω) pf
        ⟨0, 0, 0, 0⟩ (fun _ => 0) = true ∧
      plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω (plonkKZGPreprocess srs C k ω)
        pfBad ⟨0, 0, 0, 0⟩ (fun _ => 0) = false ∧
      ∃ z w, plonkKZGExtract srs C k ω 0 0 0 0 0 pf 0 (fun _ => 0) = some (z, w) ∧
        (2 : ZMod 13) ≠ z ∧ w = ((2 : ZMod 13) - z)⁻¹ • g0 ∧
        testPairing.pair p13 w (srs.g1Tau - z • testPairing.G₁.generator p13) =
          testPairing.GT.generator p13 := by
  intro ω k C srs g0 pf pfBad
  have hpair_forge :
      testPairing.pair p13 (-(1 : ZMod 13) • g0) (testPairing.G₁.generator p13) =
        testPairing.pair p13 (-(2 : ZMod 13)⁻¹ • g0)
          ((2 : ZMod 13) • testPairing.G₁.generator p13) := by
    have h1 : testPairing.pair p13 (-(1 : ZMod 13) • g0) (testPairing.G₁.generator p13) =
        (-1 : ZMod 13) • testPairing.GT.generator p13 := by
      simpa only [neg_smul, one_smul, mul_one] using
        testPairing.pair_smul_generator_smul_generator (d := p13) (-1 : ZMod 13) (1 : ZMod 13)
    have h2 : testPairing.pair p13 (-(2 : ZMod 13)⁻¹ • g0)
        ((2 : ZMod 13) • testPairing.G₁.generator p13) =
        (-(2 : ZMod 13)⁻¹ * 2) • testPairing.GT.generator p13 := by
      simpa only [neg_smul] using
        testPairing.pair_smul_generator_smul_generator (d := p13) (-(2 : ZMod 13)⁻¹) (2 : ZMod 13)
    have h3 : (-(2 : ZMod 13)⁻¹ * 2 : ZMod 13) = -1 := by
      rw [neg_mul, inv_mul_cancel₀ (by decide)]
    rw [h1, h2, h3]
  have hver : plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω
      (plonkKZGPreprocess srs C k ω) pf ⟨0, 0, 0, 0⟩ (fun _ => 0) = true := by
    rw [plonkKZGVerify_eq_true_iff]
    refine ⟨by simp [plonkKZGEvalCheck, pf], ?_, ?_⟩
    · rw [kzgVerifySingle_eq_true_iff]
      simp [pf]
    · rw [kzgVerifySingle_eq_true_iff]
      simpa only [pf, srs, KZGSRS.setup, zero_sub, mul_zero, zero_smul, sub_zero, one_smul,
        neg_smul] using hpair_forge
  have hrej : plonkKZGVerify (P := testPairing) (desc := p13) 4 srs k ω
      (plonkKZGPreprocess srs C k ω) pfBad ⟨0, 0, 0, 0⟩ (fun _ => 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [plonkKZGVerify_eq_true_iff] at h
    have h0 : (0 : ZMod 13) = -1 := by simpa [plonkKZGEvalCheck, pfBad, pf] using h.1
    exact absurd h0 (by decide)
  refine ⟨hver, hrej, 0, (2 : ZMod 13)⁻¹ • g0, ?_, by decide, by simp, ?_⟩
  · have hopen0 : (kzgOpenSingle srs (0 : (ZMod 13)[X]) 0).proof = 0 := by
      simp [kzgOpenSingle, kzgQuotient, kzgCommit_zero]
    simp [plonkKZGExtract, pf, kzgExtractTrapdoor, hopen0]
  · simp only [srs, KZGSRS.setup, zero_smul, sub_zero]
    simpa only [g0, inv_mul_cancel₀ (by decide : (2 : ZMod 13) ≠ 0), one_smul] using
      testPairing.pair_smul_generator_smul_generator (d := p13) (2 : ZMod 13)⁻¹ (2 : ZMod 13)
