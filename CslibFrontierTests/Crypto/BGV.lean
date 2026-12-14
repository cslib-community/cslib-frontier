/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.BGV.Concrete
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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.BGV Probability
  Probability.ControlTime Turing.MultiTapeTM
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

/-! ### Concrete Finite-Control Security, Noise Margins, and Breaks (`BGV.Concrete`) -/

/-- External-`module` definitional unfolding checks for `BGV.Concrete` definitions. -/
example (B : ControlProfile) (b : StageControlBudget) (W : Distinguisher)
    (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2))
    (maxLen : ℕ → ℕ) :
    (WithinModuleLWEControl 0 B D ↔
        WithinControlProfile (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 2)) encBool 0 B fun x => D x.secParam x.matrix x.target) ∧
      (WithinModuleLWEControlUpTo maxLen 0 b D ↔
        WithinControlProfileUpTo (ModuleLWE.encInput (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 2)) encBool maxLen 0 b fun x => D x.secParam x.matrix x.target) ∧
      (WithinDistinguisherControlUpTo maxLen 0 b W ↔
        WithinControlProfileUpTo (encProd encUnary encBits) encBool maxLen 0 b
          fun p => W p.1 p.2) ∧
      (samplePrepareTargetLen 2 3 maxLen 4 = gluePoly 2 3 (2 * gluePoly 2 3 (maxLen 4))) ∧
      (samplePrepareControlBudget 1 2 2 3 maxLen b 4 =
        ⟨b.tapes + 1, b.states + 2,
          samplePrepareSteps 2 3 (fun _ => b.steps) (maxLen 4)⟩) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, rfl, rfl⟩

/-- Finite-control RLWE-to-BGV, circular-security joint `(evk, ct)`, and sample-projection
transfers (`ControlProfile`, bounded `StageControlBudget` `UpTo`, and asymptotic recovery). -/
example (d q t b ℓ k : ℕ → ℕ) [∀ κ, NeZero (q κ)] (hk : ∀ κ, Odd (k κ))
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hcop : ∀ κ, Nat.Coprime (t κ) (q κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₀ κ))))
      encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (castPoly (q := q κ) (centerLiftPoly (m₁ κ))))
      encUnary (encList encNat))
    {εLWE εCirc : ℕ → ControlProfile → ℝ≥0}
    (lweMaxLen circMaxLen : ℕ → ℕ)
    {εLWEUp εCircUp : ℕ → StageControlBudget → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) WithinModuleLWEControl εLWE)
    (hlweUp : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) d q) κ =>
        ModuleLWE.realGame (secret κ) (error κ) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ)) (WithinModuleLWEControlUpTo lweMaxLen) εLWEUp)
    (hcirc : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      WithinDistinguisherControl εCirc)
    (hcircUp : Game.IndistinguishableWithin
      (fun W κ => distinguishingGame (circularRealEnsemble d q t b ℓ k hk secret error κ) (W κ))
      (fun W κ => distinguishingGame (circularIdealEnsemble d q ℓ κ) (W κ))
      (WithinDistinguisherControlUpTo circMaxLen) εCircUp)
    (hnegLWE : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun κ => εLWE κ B))
    (hnegCircRaw : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun κ => εCirc κ B))
    {bFam : ℕ → StageControlBudget} (hbFam : StageControlBudget.IsPolynomial bFam)
    (hmaxPoly : PolynomiallyBounded lweMaxLen) :
    DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error ∧
      StageControlBudget.IsPolynomial
        (fun n => samplePrepareControlBudget 1 2 2 3 lweMaxLen (bFam n) n) ∧
      ComputationallyIndistinguishable
        (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
        (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) ∧
      CircularSecure d q t b ℓ k hk secret error ∧
      (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
          WithinDistinguisherControl
          (fun κ B => 2 * εCirc κ (samplePrepareControlProfile kGlue sGlue c dGlue B))) ∧
      (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₀ κ) (W κ))
          (fun W κ =>
            distinguishingGame (evalKeyEncodedEnsemble d q t b ℓ k hk secret error m₁ κ) (W κ))
          (WithinDistinguisherControlUpTo (samplePrepareTargetLen c dGlue circMaxLen))
          (fun κ budget =>
            2 * εCircUp κ (samplePrepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ))) ∧
      (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
              (fun k => polyLaw (error k)) m₀ κ) (W κ))
          (fun W κ =>
            distinguishingGame (encodedEnsemble d q t (fun k => polyLaw (secret k))
              (fun k => polyLaw (error k)) m₁ κ) (W κ))
          (WithinDistinguisherControlUpTo (samplePrepareTargetLen c dGlue lweMaxLen))
          (fun κ budget =>
            2 * εLWEUp κ (samplePrepareControlBudget kGlue sGlue c dGlue lweMaxLen budget κ))) ∧
      (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret
              error κ) (W κ))
          (fun W κ =>
            distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
              (W κ))
          WithinDistinguisherControl
          (fun κ B => εCirc κ (samplePrepareControlProfile kGlue sGlue c dGlue B))) ∧
      (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret
              error κ) (W κ))
          (fun W κ =>
            distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ)
              (W κ))
          (WithinDistinguisherControlUpTo (samplePrepareTargetLen c dGlue circMaxLen))
          (fun κ budget =>
            εCircUp κ (samplePrepareControlBudget kGlue sGlue c dGlue circMaxLen budget κ))) := by
  refine ⟨decisionModuleLWEWith_of_controlWithin hlwe hnegLWE,
    samplePrepareControlBudget_isPolynomial 1 2 2 3 hbFam hmaxPoly,
    fixedMessage_of_controlWithin d q t secret error m₀ m₁ hcop hq ht hm₀ hm₁ hlwe hnegLWE,
    circularSecure_of_controlWithin d q t b ℓ k hk secret error hcirc hnegCircRaw,
    evalKeyFixedMessageControlWithin_of_circularSecure d q t b ℓ k hk secret error m₀ m₁
      hcop hq ht hm₀ hm₁ hcirc,
    evalKeyFixedMessageControlWithin_upTo_of_circularSecure d q t b ℓ k hk secret error m₀ m₁
      hcop hq ht hm₀ hm₁ circMaxLen hcircUp,
    fixedMessageControlWithin_upTo_of_moduleLWE d q t secret error m₀ m₁ hcop hq ht hm₀ hm₁
      lweMaxLen hlweUp,
    moduleLWEControlWithin_of_circularControlWithin d q t b ℓ k hk secret error hcirc,
    moduleLWEControlWithin_upTo_of_circularControlWithin d q t b ℓ k hk secret error
      circMaxLen hcircUp⟩

/-- Dimensionless `< 1` noise-margin criteria on `leveledParams1` and `modSwitch`. -/
example (s a : Negacyclic (ZMod 127) 4) (m : Negacyclic (ZMod 2) 4) :
    leveledParams1.SatisfiesChain 1 10 ∧
      ((PMF.pure (0 : Negacyclic ℤ 4)).toOuterMeasure
        {e | decrypt 2 s (encrypt 2 s a e m) ≠ m}).toReal < 1 ∧
      (∃ v' : Negacyclic ℤ 4,
        (modSwitch 2 1021 127 (encrypt 2 (castPoly witnessS) (castPoly witnessE₂) witnessE₁
          witnessM₁)).phase (castPoly (q := 127) witnessS) = castPoly (q := 127) v' ∧
        castPoly (q := 2) v' = witnessM₁ ∧
        (∀ i : Fin 4, |(v'.coeffs i : ℝ)| ≤ 25)) := by
  refine ⟨leveledParams1.satisfiesChain_of_margin (by norm_num) (by norm_num [leveledParams1])
      (fun j hj => by interval_cases j; norm_num [leveledParams1])
      (fun j hj => by interval_cases j; norm_num [leveledParams1]),
    decryptFailProb_lt_one_of_coordTail (B_e := 0) (p_coord := 0) (PMF.pure 0) s a m (by decide)
      (fun i => by
        rw [PMF.toOuterMeasure_apply, tsum_eq_single (0 : Negacyclic ℤ 4)]
        · simp only [Set.mem_ofPred_eq, Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero,
            Nat.cast_zero, lt_irrefl, not_false_eq_true, Set.indicator_of_notMem,
            ENNReal.toReal_zero, le_rfl]
        · intro x hx
          simp only [PMF.pure_apply, hx, ↓reduceIte, Set.indicator_apply, ite_self])
      (by norm_num), ?_⟩
  let ct := encrypt 2 (castPoly (q := 1021) witnessS) (castPoly witnessE₂) witnessE₁ witnessM₁
  let v : Negacyclic ℤ 4 := centerLiftPoly witnessM₁ + ((2 : ℕ) : ℤ) • witnessE₁
  obtain ⟨v', hph', hcast', hv', _⟩ := modSwitch_shrinks_of_margin (d := 4) (t := 2) (q := 1021)
    (q' := 127) (B_s := 1) (by decide) (by decide) (by decide) (by decide) witnessS
    (fun i => by fin_cases i <;> decide) ct v witnessM₁ (phase_encrypt 2 _ _ _ _)
    (by rw [map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]) (B := 25)
    (by norm_num) (fun i => by
      have hi : |v.coeffs i| ≤ 25 := by fin_cases i <;> decide
      exact_mod_cast hi) (by norm_num) (by norm_num)
  exact ⟨v', hph', hcast', hv'⟩

/-- Coupled leveled correctness and finite-control privacy `< 1` regime criterion on
`leveledParams1` (`q₁ = 15001`, `q₀ = 127`) with a non-zero bounded ternary integer noise law over
`{-1, 0, 1}^4`. -/
example (m₀ m₁ : Negacyclic (ZMod 2) 4)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : let ternaryLaw : PMF (Negacyclic ℤ 4) :=
        (PMF.uniformOfFintype (Fin 4 → Fin 3)).map fun v =>
          Negacyclic.ofCoeffs fun i => (v i : ℤ) - 1
      Game.IndistinguishableWithin
        (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 4)
          (fun _ => 15001)) κ =>
          ModuleLWE.realGame
            (ternaryLaw.map fun s _ => (castPoly (q := 15001) s).coeffs)
            (ternaryLaw.map fun e _ => (castPoly (q := 15001) e).coeffs) (D κ))
        (fun D κ => ModuleLWE.randomGame (D κ)) WithinModuleLWEControl ε) :
    let ternaryLaw : PMF (Negacyclic ℤ 4) :=
      (PMF.uniformOfFintype (Fin 4 → Fin 3)).map fun v =>
        Negacyclic.ofCoeffs fun i => (v i : ℤ) - 1
    (0 < (1 : ℝ) - 2 * 4 * 0) ∧
      (∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
        Game.IndistinguishableWithin
          (fun W κ => distinguishingGame
            (encodedEnsemble (fun _ => 4) (fun _ => 15001) (fun _ => 2)
              (fun _ => ternaryLaw.map (castPoly (q := 15001)))
              (fun _ => ternaryLaw.map (castPoly (q := 15001)))
              (fun _ => m₀) κ) (W κ))
          (fun W κ => distinguishingGame
            (encodedEnsemble (fun _ => 4) (fun _ => 15001) (fun _ => 2)
              (fun _ => ternaryLaw.map (castPoly (q := 15001)))
              (fun _ => ternaryLaw.map (castPoly (q := 15001)))
              (fun _ => m₁) κ) (W κ))
          WithinDistinguisherControl
          (fun κ prof => 2 * ε κ (samplePrepareControlProfile kGlue sGlue c dGlue prof))) := by
  let ternaryLaw : PMF (Negacyclic ℤ 4) :=
    (PMF.uniformOfFintype (Fin 4 → Fin 3)).map fun v =>
      Negacyclic.ofCoeffs fun i => (v i : ℤ) - 1
  have htail : ∀ i : Fin 4,
      (ternaryLaw.toOuterMeasure {e | ((1 : ℕ) : ℤ) < |e.coeffs i|}).toReal ≤ 0 := fun i => by
    rw [PMF.toOuterMeasure_apply]
    have hzero : ∀ e, {e : Negacyclic ℤ 4 | ((1 : ℕ) : ℤ) < |e.coeffs i|}.indicator
        (fun x => ternaryLaw x) e = 0 := fun e => by
      by_cases he : e ∈ {e : Negacyclic ℤ 4 | ((1 : ℕ) : ℤ) < |e.coeffs i|}
      · rw [Set.indicator_of_mem he]
        by_contra hne
        have hmem : e ∈ ternaryLaw.support := (PMF.mem_support_iff _ _).mpr hne
        rw [PMF.mem_support_map_iff] at hmem
        obtain ⟨v, -, rfl⟩ := hmem
        have hv := (v i).isLt
        simp only [Set.mem_ofPred_eq, lt_abs] at he
        omega
      · exact Set.indicator_of_notMem he _
    simp only [hzero, tsum_zero, ENNReal.toReal_zero, le_rfl]
  have : NeZero (leveledParams1.q 1) := ⟨by decide⟩
  have hreg := bgvRegime_lt_one_of_margins (N := fun _ => 2) (A := fun _ => 1) (B_e := fun _ => 1)
    (P := fun _ => leveledParams1) (fun _ => ternaryLaw) (fun _ => ternaryLaw) (fun _ => witnessS)
    (fun _ i => by fin_cases i <;> decide)
    (fun _ j => ⟨fun r =>
      let s : Negacyclic (ZMod (leveledParams1.q j)) 4 := castPoly witnessS
      let a : Negacyclic (ZMod (leveledParams1.q j)) 4 := castPoly witnessE₂
      ⟨a, a * s + (2 ^ (r.val * leveledParams1.b j) : ZMod (leveledParams1.q j)) • (s ^ 2) +
        (2 : ZMod (leveledParams1.q j)) • castPoly (q := leveledParams1.q j) witnessE₁⟩⟩)
    (fun _ _ _ => witnessE₁)
    (fun _ => ⟨fun j _ r => by
        simp only [Ciphertext.phase]
        rw [castPoly_smul_nat]
        simp only [Nat.cast_ofNat]
        abel,
      fun _ _ _ i => by dsimp only [leveledParams1]; fin_cases i <;> decide⟩)
    (fun _ => by decide) (fun _ idx => if idx.val = 0 then witnessM₁ else witnessM₂)
    (fun _ _ => castPoly witnessE₂) (p_coord := fun _ => 0) (B := fun _ => 10)
    (fun _ => by decide) (fun _ => htail) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num [leveledParams1])
    (fun _ j hj => by interval_cases j; norm_num [leveledParams1])
    (fun _ j hj => by interval_cases j; norm_num [leveledParams1])
    (fun _ => by norm_num [leveledParams1])
    (fun _ => m₀) (fun _ => m₁) (fun _ => by decide)
    (ComputableInPolyTime.const (leveledParams1.q 1))
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
    hlwe
  exact ⟨(hreg.1 0).1, hreg.2⟩

/-- Unconditional concrete finite-control breaks (non-coprime `t, q` under uniform secret and noise,
zero secret/noise, uniform-secret zero noise) and exact parameter/noise sharpness witnesses. -/
example (s a : Negacyclic (ZMod 8) 1) :
    (¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => polyLaw (PMF.uniformOfFintype _))
        (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 1))
      (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
        (fun _ => polyLaw (PMF.uniformOfFintype _))
        (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 0))) ∧
      (¬ Game.IndistinguishableWithin
        (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
          (fun _ => polyLaw (PMF.uniformOfFintype _))
          (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 1) k) (W k))
        (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 4) (fun _ => 2)
          (fun _ => polyLaw (PMF.uniformOfFintype _))
          (fun _ => polyLaw (PMF.uniformOfFintype _)) (fun _ => 0) k) (W k))
        WithinDistinguisherControl (fun _ _ => (4 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin
        (fun (D : ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2)) k =>
          ModuleLWE.realGame (PMF.pure 0) (PMF.pure 0) (D k))
        (fun D k => ModuleLWE.randomGame (D k)) WithinModuleLWEControl (fun _ _ => (4 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin
        (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2)
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
        (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2)
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
        WithinDistinguisherControl (fun _ _ => (2 : ℝ≥0)⁻¹)) ∧
      (¬ Game.IndistinguishableWithin
        (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2)
          (fun _ => polyLaw (PMF.uniformOfFintype _))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 0) k) (W k))
        (fun W k => distinguishingGame (encodedEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2)
          (fun _ => polyLaw (PMF.uniformOfFintype _))
          (fun _ => polyLaw (PMF.pure 0)) (fun _ => 1) k) (W k))
        WithinDistinguisherControl (fun _ _ => (4 : ℝ≥0)⁻¹)) ∧
      (decrypt 3 s (encrypt 3 s a (-1 : Negacyclic ℤ 1) (2 : Negacyclic (ZMod 3) 1)) ≠ 2) ∧
      (decrypt 2 (castPoly (q := 4) (2 : Negacyclic ℤ 1))
        (modSwitch 2 5 4 (encrypt 2 (castPoly (q := 5) (2 : Negacyclic ℤ 1)) 2 0 0)) ≠ 0) ∧
      (|negacyclicMul (fun _ : Fin 4 => (3 : ℤ)) (fun _ : Fin 4 => (5 : ℤ)) ⟨3, by decide⟩| =
        60) :=
  ⟨not_fixedMessage_of_nonCoprime 1 4 2 2
      (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    not_bgvControlWithin_of_nonCoprime (fun _ => 1) (fun _ => 4) (fun _ => 2)
      (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) 2 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ => by norm_num),
    not_moduleLWEControlWithin_zeroSecretError (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 2) 0 (by decide) (by decide) (fun _ _ => by
        rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]; norm_num),
    not_bgvControlWithin_zeroSecretError (fun _ => 1) (fun _ => 2) (fun _ => 2) 0
      (by decide) (by decide) (by decide) (fun _ _ => by norm_num),
    not_bgvControlWithin_zeroNoise (fun _ => 1) (fun _ => 2) (fun _ => 2)
      (fun _ => PMF.uniformOfFintype _) 0 (by decide) (by decide) (by decide)
      (fun _ _ => by norm_num),
    (not_decrypt_encrypt_of_two_mul_eq_q s a).2.2.2.2,
    modSwitch_fails_without_congruence.2.2,
    (negacyclicMul_attains_bound (by decide : 0 < 4) 3 5).2.2⟩

end CslibFrontierTests.Crypto.BGV
