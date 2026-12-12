/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.BGV
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.RLWEZeroSecret

/-!
# Concrete Witnesses and Assumption Nonvacuity for BGV Evaluation and Confidentiality

External-module computable checks, multi-premise non-vacuity witnesses, and assumption nonvacuity
for `CslibFrontier.Crypto.Computational.RLWE.BGV`:

1. **Direct computable evaluations** (proved by `decide` without theorem rewriting):
   centered lifting across the `q / 2` wraparound boundary, `roundCongruent` for `t = 2` and
   `t = 3`, and direct concrete `encrypt` / `decrypt` / `+` / `mulRelin` / `modSwitch` /
   `automorphKeySwitch` evaluations.
2. **Concrete multi-premise BGV witness at `d = 4, t = 2, q₁ = 1021, q₀ = 127`**
   (`witness_d4_t2_q1021_q127`): multiplication with nonzero `2`-scaled relinearization noise
   `e_ks ≠ 0` and bound `‖v_mul‖_∞ ≤ 156`, and residue-preserving modulus switching with strict
   noise shrinkage `‖v'‖_∞ < 25 < 156`.
3. **Concrete 1-level `LeveledParams` & `leveledEval_correct_of_chain` witness at
   `d = 4, t = 2, L = 1, q₁ = 15001, q₀ = 127`** (`witness_leveled_d4_t2_L1`): instantiates
   `LeveledParams`, proves `SatisfiesChain 1 10` and `2 * (1 * 10) < 127`, and evaluates a depth-1
   multiplication circuit end-to-end via `leveledEval_correct_of_chain`.
4. **Joint-pseudorandomness nonvacuity** (`not_circularSecure_zeroSecretNoise`): proves
   `¬ BGV.CircularSecure` when secret and error are point-mass zero at `d = 1, q = 2`, showing the
   assumption fails on an insecure instance with constant distinguishing advantage `1 / 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BGV Probability Turing.MultiTapeTM
open scoped Matrix NNReal

/-! ### Direct Computable Evaluations -/

/-- Direct computable checks of `centerLiftPoly` across the `q / 2` boundary and `roundCongruent`
preserving residues modulo `t = 2` and `t = 3`. -/
example :
    centerLiftPoly (Negacyclic.ofCoeffs ![0, 510, 511, 1020] : Negacyclic (ZMod 1021) 4) =
        Negacyclic.ofCoeffs ![0, 510, -510, -1] ∧
      roundCongruent 2 1021 127 501 = 63 ∧
      roundCongruent 2 1021 127 (-500) = -62 ∧
      roundCongruent 3 1000 100 331 = 34 ∧
      roundCongruent 3 1000 100 (-332) = -32 := by
  decide

/-! ### Concrete Multi-Premise Witness at `d = 4, t = 2, q₁ = 1021, q₀ = 127` -/

private def witnessS : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessM₁ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]
private def witnessM₂ : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 1]
private def witnessA₁ : Negacyclic (ZMod 1021) 4 := Negacyclic.ofCoeffs ![31, 145, 509, 887]
private def witnessA₂ : Negacyclic (ZMod 1021) 4 := Negacyclic.ofCoeffs ![73, 412, 19, 603]
private def witnessE₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
private def witnessE₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, -1, 1, 0]

private def witnessRlkA : Fin 5 → Negacyclic (ZMod 1021) 4 :=
  ![Negacyclic.ofCoeffs ![11, 23, 37, 53], Negacyclic.ofCoeffs ![71, 89, 101, 131],
    Negacyclic.ofCoeffs ![157, 193, 211, 241], Negacyclic.ofCoeffs ![277, 307, 331, 359],
    Negacyclic.ofCoeffs ![401, 439, 463, 503]]

private def witnessERlk : Fin 5 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![1, 0, -1, 0], Negacyclic.ofCoeffs ![0, 1, 0, -1],
    Negacyclic.ofCoeffs ![-1, 0, 1, 0], Negacyclic.ofCoeffs ![0, -1, 1, 0],
    Negacyclic.ofCoeffs ![1, -1, 0, 1]]

private def witnessRlk : KeySwitchKey 4 1021 5 where
  entries j :=
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    ⟨witnessRlkA j, witnessRlkA j * s₁ + (2 ^ (j.val * 2) : ZMod 1021) • (s₁ ^ 2) +
      (2 : ZMod 1021) • castPoly (witnessERlk j)⟩

private def witnessAutk : KeySwitchKey 4 1021 5 where
  entries j :=
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    ⟨witnessRlkA j, witnessRlkA j * s₁ + (2 ^ (j.val * 2) : ZMod 1021) •
      galoisAutomorph 5 ⟨2, rfl⟩ s₁ + (2 : ZMod 1021) • castPoly (witnessERlk j)⟩

/-- Direct computable checks of `decrypt`, `+`, `mulRelin`, `modSwitch`, and `automorphKeySwitch` on
the concrete `d = 4, t = 2, q₁ = 1021, q₀ = 127` ciphertexts (without theorem rewriting). -/
example :
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    let s₀ : Negacyclic (ZMod 127) 4 := castPoly witnessS
    let ct₁ := encrypt 2 s₁ witnessA₁ witnessE₁ witnessM₁
    let ct₂ := encrypt 2 s₁ witnessA₂ witnessE₂ witnessM₂
    let ct_mul := mulRelin 2 5 witnessRlk ct₁ ct₂
    decrypt 2 s₁ ct₁ = witnessM₁ ∧
      decrypt 2 s₁ (ct₁ + ct₂) = witnessM₁ + witnessM₂ ∧
      decrypt 2 s₁ ct_mul = witnessM₁ * witnessM₂ ∧
      decrypt 2 s₀ (modSwitch 2 1021 127 ct_mul) = witnessM₁ * witnessM₂ ∧
      decrypt 2 s₁ (automorphKeySwitch 2 5 5 ⟨2, rfl⟩ witnessAutk ct₁) =
        galoisAutomorph 5 ⟨2, rfl⟩ witnessM₁ := by
  decide

/-- Concrete multi-premise witness at `d = 4, t = 2, q₁ = 1021, q₀ = 127` exercising
`mul_phase_and_noise_le` and `modSwitch_phase_and_noise_le` with nonzero `e_ks`
(`‖v_mul‖_∞ ≤ 156`) and strict noise shrinkage (`‖v'‖_∞ < 25 < 156`); decryption of the same
ciphertexts is checked directly by the `decide` example above. -/
theorem witness_d4_t2_q1021_q127 :
    let s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
    let s₀ : Negacyclic (ZMod 127) 4 := castPoly witnessS
    let ct₁ := encrypt 2 s₁ witnessA₁ witnessE₁ witnessM₁
    let ct₂ := encrypt 2 s₁ witnessA₂ witnessE₂ witnessM₂
    let ct_mul := mulRelin 2 5 witnessRlk ct₁ ct₂
    let ct_sw := modSwitch 2 1021 127 ct_mul
    let e_ks := polyDecomp 2 5 (ct₁.mask * ct₂.mask) ⬝ᵥ witnessERlk
    e_ks ≠ 0 ∧
      (∃ v_mul : Negacyclic ℤ 4, ct_mul.phase s₁ = castPoly v_mul ∧
        castPoly (q := 2) v_mul = witnessM₁ * witnessM₂ ∧
        ∀ i : Fin 4, |v_mul.coeffs i| ≤ 156) ∧
      (∃ v' : Negacyclic ℤ 4, ct_sw.phase s₀ = castPoly v' ∧
        castPoly (q := 2) v' = witnessM₁ * witnessM₂ ∧
        ∀ i : Fin 4, |(v'.coeffs i : ℝ)| < 25) := by
  dsimp only
  set s₁ : Negacyclic (ZMod 1021) 4 := castPoly witnessS
  set s₀ : Negacyclic (ZMod 127) 4 := castPoly witnessS
  set ct₁ := encrypt 2 s₁ witnessA₁ witnessE₁ witnessM₁
  set ct₂ := encrypt 2 s₁ witnessA₂ witnessE₂ witnessM₂
  set ct_mul := mulRelin 2 5 witnessRlk ct₁ ct₂
  set ct_sw := modSwitch 2 1021 127 ct_mul
  have hs_bd : ∀ i : Fin 4, |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have herlk_bd : ∀ (j : Fin 5) (i : Fin 4), |(witnessERlk j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hrlk : IsKSK 2 s₁ (s₁ ^ 2) witnessRlk fun j => ((2 : ℕ) : ℤ) • witnessERlk j := fun j => by
    simp only [Ciphertext.phase, witnessRlk, s₁]
    rw [castPoly_smul_nat]
    simp only [Nat.cast_ofNat]
    abel
  let v₁ : Negacyclic ℤ 4 := centerLiftPoly witnessM₁ + ((2 : ℕ) : ℤ) • witnessE₁
  let v₂ : Negacyclic ℤ 4 := centerLiftPoly witnessM₂ + ((2 : ℕ) : ℤ) • witnessE₂
  have hv₁_bd : ∀ i : Fin 4, |v₁.coeffs i| ≤ (3 : ℕ) := fun i => by fin_cases i <;> decide
  have hv₂_bd : ∀ i : Fin 4, |v₂.coeffs i| ≤ (3 : ℕ) := fun i => by fin_cases i <;> decide
  have hph₁ : ct₁.phase s₁ = castPoly v₁ := phase_encrypt 2 s₁ _ _ _
  have hph₂ : ct₂.phase s₁ = castPoly v₂ := phase_encrypt 2 s₁ _ _ _
  have hm₁_mod : castPoly (q := 2) v₁ = witnessM₁ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  have hm₂_mod : castPoly (q := 2) v₂ = witnessM₂ := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]
  obtain ⟨hmul_ph, hmul_mod, hmul_bd⟩ := mul_phase_and_noise_le (t := 2) 2 5 1 3 3
    (by decide) s₁ witnessRlk witnessERlk hrlk herlk_bd ct₁ ct₂ v₁ v₂ _ _
    hph₁ hph₂ hm₁_mod hm₂_mod hv₁_bd hv₂_bd
  let v_mul : Negacyclic ℤ 4 :=
    v₁ * v₂ + ((2 : ℕ) : ℤ) • (polyDecomp 2 5 (ct₁.mask * ct₂.mask) ⬝ᵥ witnessERlk)
  have hv_mul_bd : ∀ i : Fin 4, |v_mul.coeffs i| ≤ 156 := fun i =>
    (hmul_bd i).trans (by decide : ((4 * 3 * 3 + 2 * 5 * 4 * (2 ^ 2 - 1) * 1 : ℕ) : ℤ) ≤ 156)
  obtain ⟨v', hsw_ph, hsw_cast, hsw_bd⟩ := modSwitch_phase_and_noise_le (t := 2)
    (q := 1021) (q' := 127) (B_s := 1) (by decide) (by decide) (by decide)
    witnessS hs_bd ct_mul v_mul hmul_ph
  have hv'_lt : ∀ i : Fin 4, |(v'.coeffs i : ℝ)| < 25 := fun i => by
    have h1 := hsw_bd i
    have h2 : |(v_mul.coeffs i : ℝ)| ≤ 156 := by exact_mod_cast hv_mul_bd i
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (127 : ℝ) / 1021 by positivity)
    linarith
  exact ⟨by decide, ⟨v_mul, hmul_ph, hmul_mod, hv_mul_bd⟩,
    ⟨v', hsw_ph, hsw_cast.trans hmul_mod, hv'_lt⟩⟩

/-! ### Concrete 1-Level `LeveledParams` & `leveledEval_correct_of_chain` Witness -/

private def leveledParams1 : LeveledParams 4 2 1 where
  q := fun ℓ => if ℓ = 0 then 127 else 15001
  b := fun _ => 2
  ksLen := fun _ => 7
  freshBd := 3
  kskBd := 1
  secretBd := 1
  ht := by decide
  hq_pos ℓ hℓ := by interval_cases ℓ <;> decide
  hq_mono ℓ hℓ := by interval_cases ℓ; decide
  hq_mod ℓ hℓ := by interval_cases ℓ; decide
  hq_decomp ℓ hℓ := by interval_cases ℓ <;> decide

/-- Concrete 1-level `leveledEval_correct_of_chain` witness at
`d = 4, t = 2, L = 1, q₁ = 15001, q₀ = 127`: satisfies `SatisfiesChain 1 10` and
`2 * (1 * 10) < 127`, evaluating a depth-1 multiplication circuit
`mulModSwitch (input 0) (input 1)` with nonzero KSK errors to `witnessM₁ * witnessM₂`. -/
theorem witness_leveled_d4_t2_L1 :
    let P := leveledParams1
    let e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ 4 := fun _ _ => witnessE₁
    let rlk : ∀ j, KeySwitchKey 4 (P.q j) (P.ksLen j) := fun j =>
      ⟨fun r =>
        let s : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessS
        let a : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessE₂
        ⟨a, a * s + (2 ^ (r.val * P.b j) : ZMod (P.q j)) • (s ^ 2) +
          (2 : ZMod (P.q j)) • castPoly (q := P.q j) (e_rlk j r)⟩⟩
    let inputs : ℕ → Negacyclic (ZMod 2) 4 := fun idx => if idx = 0 then witnessM₁ else witnessM₂
    let cts : ℕ → Ciphertext 4 (P.q 1) := fun idx =>
      encrypt 2 (castPoly witnessS) (castPoly witnessE₂) witnessE₁ (inputs idx)
    let c : Circuit 4 2 1 0 := .mulModSwitch (by decide) (.input 0) (.input 1)
    P.SatisfiesChain 1 10 ∧
      decrypt 2 (castPoly (q := P.q 0) witnessS) (c.evalCt P rlk cts) =
        witnessM₁ * witnessM₂ := by
  dsimp only
  set P := leveledParams1
  set e_rlk : ∀ j, Fin (P.ksLen j) → Negacyclic ℤ 4 := fun _ _ => witnessE₁
  set rlk : ∀ j, KeySwitchKey 4 (P.q j) (P.ksLen j) := fun j =>
    ⟨fun r =>
      let s : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessS
      let a : Negacyclic (ZMod (P.q j)) 4 := castPoly witnessE₂
      ⟨a, a * s + (2 ^ (r.val * P.b j) : ZMod (P.q j)) • (s ^ 2) +
        (2 : ZMod (P.q j)) • castPoly (q := P.q j) (e_rlk j r)⟩⟩
  set inputs : ℕ → Negacyclic (ZMod 2) 4 := fun idx => if idx = 0 then witnessM₁ else witnessM₂
  set cts : ℕ → Ciphertext 4 (P.q 1) := fun idx =>
    encrypt 2 (castPoly witnessS) (castPoly witnessE₂) witnessE₁ (inputs idx)
  have hchain : P.SatisfiesChain 1 10 := by
    refine ⟨by norm_num, by norm_num [P, leveledParams1], fun j hj => ?_, fun j hj => ?_⟩
    · interval_cases j
      norm_num [P, leveledParams1]
    · interval_cases j
      norm_num [P, leveledParams1]
  refine ⟨hchain, ?_⟩
  have hs : ∀ i : Fin 4, |witnessS.coeffs i| ≤ P.secretBd := fun i => by
    fin_cases i <;> decide
  have hrlk : P.ValidRelinKeys witnessS rlk e_rlk :=
    ⟨fun j _ r => by
      simp only [Ciphertext.phase, rlk]
      rw [castPoly_smul_nat]
      simp only [Nat.cast_ofNat]
      abel,
     fun _ _ _ i => by
       dsimp only [e_rlk, P, leveledParams1]
       fin_cases i <;> decide⟩
  have hfresh : P.ValidFreshInputs witnessS inputs cts := fun idx => by
    refine ⟨centerLiftPoly (inputs idx) + ((2 : ℕ) : ℤ) • witnessE₁,
      phase_encrypt 2 _ _ _ _,
      by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero],
      fun i => ?_⟩
    dsimp only [inputs, P, leveledParams1]
    by_cases hidx : idx = 0
    · simp only [hidx, ↓reduceIte]
      fin_cases i <;> decide
    · simp only [hidx, ↓reduceIte]
      fin_cases i <;> decide
  exact leveledEval_correct_of_chain P witnessS hs rlk e_rlk hrlk inputs cts hfresh hchain
    (by norm_num [P, leveledParams1]) (.mulModSwitch (by decide) (.input 0) (.input 1))
    (by decide)

/-! ### Nonvacuity of `BGV.CircularSecure` -/

private def firstBPos (_ : ℕ) (word : List Bool) : ProbComp Bool :=
  pure (decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.headD 0))

private theorem firstBPos_ppt : IsPPT encBool firstBPos := by
  have hdec := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hread : ComputableInPolyTime
      (fun word =>
        decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word).2.headD 0))
      encBits encBool := by
    polytime
  exact hread.isPPTOn.preprocess (by polytime)

private theorem firstBPos_decode
    (p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)) :
    decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
      (ModuleLWE.encodeSample p)).2.headD 0) = decide (0 < (p.2 0 0).val) := by
  rw [ModuleLWE.encodeSample, Decoder.decode_enc]
  rfl

private theorem distinguishingGame_zeroReal (κ : ℕ) :
    distinguishingGame
      (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
        zeroRank1Law zeroRank1Law κ)
      (firstBPos κ) = PMF.pure false := by
  have hzero (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2)) :
      decide (0 < ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
        (ModuleLWE.encodeSample (A, ModuleLWE.sample A (0 : Fin 1 → Fin 1 → ZMod 2) 0))).2.headD 0)
      = false := by
    rw [firstBPos_decode, zeroSecret_sample_eq_zero]
    rfl
  simp only [distinguishingGame_eq_bind, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw, zeroRank1Law,
    firstBPos, pmf_norm, hzero, PMF.bind_const]

private theorem distinguishingGame_uniform_apply (κ : ℕ) :
    distinguishingGame
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
      (firstBPos κ) true = 2⁻¹ := by
  simpa only [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble, firstBPos,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
    firstBPos_decode] using uniform_rank1_mod2_prob_half (fun p => decide (0 < (p.2 0 0).val))
    (by decide)

/-- `BGV.CircularSecure` fails when the secret and error laws are point-mass zero at
`d = 1, q = 2`: projecting to rank-1 `DecisionModuleLWEWith` gives constant distinguishing
advantage `1 / 2`. -/
theorem not_circularSecure_zeroSecretNoise :
    ¬ CircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law := by
  intro hcirc
  have hneg := hcirc.decisionModuleLWEWith.encoded firstBPos firstBPos_ppt
  have hadv (κ : ℕ) : Game.advantage
      (distinguishingGame
        (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)
          zeroRank1Law zeroRank1Law κ) (firstBPos κ))
      (distinguishingGame
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) κ)
        (firstBPos κ)) = 2⁻¹ := by
    rw [Game.advantage, distinguishingGame_zeroReal, Game.succProbability, Game.succProbability,
      distinguishingGame_uniform_apply, PMF.pure_apply, ite_eq_right (by decide)]
    apply NNReal.eq
    rw [coe_nnDist, NNReal.dist_eq]
    ennreal_to_nnreal
    norm_num
  exact not_negligible_const (by norm_num) (hneg.congr hadv)

/-- External-`module` definitional unfolding witnesses confirming that all nine BGV security-law,
encoded-ensemble, and circular-security definitions are `@[expose]`d to downstream modules. -/
example (errLaw secLaw : PMF (Negacyclic (ZMod 2) 1))
    (s : Negacyclic (ZMod 2) 1) (m : Negacyclic (ZMod 1) 1) :
    (encryptLaw errLaw s m = do
        let a ← PMF.uniformOfFintype (Negacyclic (ZMod 2) 1)
        let e ← errLaw
        return encryptMod 1 s a e m) ∧
      (ciphertextLaw secLaw errLaw m = do
        let s' ← secLaw
        encryptLaw errLaw s' m) ∧
      (encodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1)
          (fun _ => secLaw) (fun _ => errLaw) (fun _ => m) 0 =
        (ciphertextLaw secLaw errLaw m).map encodeCiphertext) ∧
      (withEvalKeysLaw 1 1 1 ⟨0, rfl⟩ secLaw errLaw m = do
        let s' ← secLaw
        let rlk ← kskLaw 1 1 (errLaw.map ((1 : ZMod 2) • ·)) s' (s' ^ 2)
        let autk ← kskLaw 1 1 (errLaw.map ((1 : ZMod 2) • ·)) s'
          (galoisAutomorph 1 ⟨0, rfl⟩ s')
        let ct ← encryptLaw errLaw s' m
        return (⟨rlk, autk⟩, ct)) ∧
      (withUniformEvalKeysLaw 1 secLaw errLaw m = do
        let evk ← PMF.uniformOfFintype (EvalKeyPair 1 2 1)
        let ct ← ciphertextLaw secLaw errLaw m
        return (evk, ct)) ∧
      (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law 0 = do
        let s' ← zeroRank1Law 0
        let sP := Negacyclic.ofCoeffs (s' 0)
        let rlk ← kskLaw 1 1 ((polyLaw (zeroRank1Law 0)).map ((1 : ZMod 2) • ·)) sP (sP ^ 2)
        let autk ← kskLaw 1 1 ((polyLaw (zeroRank1Law 0)).map ((1 : ZMod 2) • ·)) sP
          (galoisAutomorph 1 ⟨0, rfl⟩ sP)
        let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2))
        let e ← zeroRank1Law 0
        return encodeEvalAndSample ⟨rlk, autk⟩
          (ModuleLWE.encodeSample (A, ModuleLWE.sample A s' e))) ∧
      (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) 0 = do
        let evk ← PMF.uniformOfFintype (EvalKeyPair 1 2 1)
        let p ← PMF.uniformOfFintype
          (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2))
        return encodeEvalAndSample evk (ModuleLWE.encodeSample p)) ∧
      (CircularSecure (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law ↔
        ComputationallyIndistinguishable
          (circularRealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
            (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law)
          (circularIdealEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1))) ∧
      (evalKeyEncodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 1) (fun _ => ⟨0, rfl⟩) zeroRank1Law zeroRank1Law (fun _ => m) 0 =
        (withEvalKeysLaw 1 1 1 ⟨0, rfl⟩ (polyLaw (zeroRank1Law 0)) (polyLaw (zeroRank1Law 0)) m).map
          fun x => encodeEvalAndSample x.1 (encodeCiphertext x.2)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl⟩

end CslibFrontierTests.Crypto.BGV
