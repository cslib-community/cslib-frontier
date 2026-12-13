/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound
import CslibFrontier.Crypto.Game.Quantum
import CslibFrontier.Foundations.Quantum.POVM.Mixture

/-!
# Concrete POVM Distinguishing Attacks on Sub-`2n`-Bit Quantum Channels

Finite, fixed-register distinguishing witnesses complementing
`CslibFrontier.Crypto.Protocols.Quantum.OneTimePad` and
`CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound`:

* Any private quantum channel attempt on `n = |α|` qubits using fewer than `4ⁿ` keys or key
  entropy strictly below `2n` distinguishes some unentangled product state `ψ₁` from any given
  unit state `ψ₀` with strictly positive `Game.advantage` under a two-outcome POVM (`helstromPOVM`).
* Restricting the quantum one-time pad to `n`-bit bit-flips `X^a` (`pauliXOnlyAvg`) achieves
  exact `Game.advantage = 1` between `|+⟩^{⊗ n}` (`plusAllVec`) and a single-qubit `|-⟩`
  variant (`minusAtVec i₀`) under the `X_{i₀}` measurement (`hadamardBitPOVM i₀`).

## Main definitions

* `Cslib.Crypto.Protocols.Quantum.pauliXOnlyAvg`: `n`-bit bit-flip-only Pauli averaging.
* `Cslib.Crypto.Protocols.Quantum.plusAllVec`, `Cslib.Crypto.Protocols.Quantum.minusAtVec`:
  equal-superposition `n`-qubit test states differing on qubit `i₀`.
* `Cslib.Crypto.Protocols.Quantum.hadamardBitPOVM`: single-qubit `X`-basis projective measurement.

## Main results

* `Cslib.Crypto.Protocols.Quantum.exists_distinguisher_of_card_lt_four_pow`: `< 4ⁿ` keys yield a
  strictly positive POVM distinguishing advantage between two unentangled `n`-qubit states.
* `Cslib.Crypto.Protocols.Quantum.exists_distinguisher_of_entropy_lt_two_mul_card`: key entropy
  `< 2n` yields a strictly positive POVM distinguishing advantage between two unentangled
  `n`-qubit states.
* `Cslib.Crypto.Protocols.Quantum.isDensityMatrix_pauliXOnlyAvg`: `pauliXOnlyAvg` preserves density
  matrices.
* `Cslib.Crypto.Protocols.Quantum.advantage_pauliXOnlyAvg_hadamardBitPOVM`: `X`-only QOTP suffers
  exact distinguishing advantage `1`.

## References

* [A. Ambainis, M. Mosca, A. Tapp, R. de Wolf, *Private Quantum
  Channels*][AmbainisMoscaTappdeWolf2000], Sections 4–5.
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019], Chapters 15 and 18.
-/

public section

namespace Cslib.Crypto.Protocols.Quantum

open Cslib.Quantum Cslib.Crypto Cslib.BitString Cslib.Probability.PMF Matrix
open scoped ComplexOrder

/-! ### Sub-`4ⁿ` key and sub-`2n` entropy distinguishing witnesses -/

private theorem exists_distinguisher_of_not_pqc {α K κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    (hnot : ¬ ∃ ρ₀, IsPrivateQuantumChannel (unentangledPureStates α) p U ρa ρ₀)
    {ψ₀ : EuclideanSpace ℂ (α → Bool)} (hψ₀ : ‖ψ₀‖ = 1) :
    ∃ ψ₁ : EuclideanSpace ℂ (α → Bool),
      ∃ h₁ : ψ₁ ∈ unentangledPureStates α,
        ∃ M : POVM Bool ((α → Bool) × κ),
          0 < (Game.advantage
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₁))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState
                (norm_eq_one_of_mem_unentangledPureStates h₁))))
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₀))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))) : ℝ) := by
  let σ₀ := encryptAvg p U ρa (pureState ψ₀)
  have hσ₀ : IsDensityMatrix σ₀ :=
    isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀)
  have hfail : ¬ IsPrivateQuantumChannel (unentangledPureStates α) p U ρa σ₀ :=
    fun hpqc => hnot ⟨σ₀, hpqc⟩
  have hne_ex : ∃ ψ₁ ∈ unentangledPureStates α, encryptAvg p U ρa (pureState ψ₁) ≠ σ₀ := by
    by_contra hall
    push Not at hall
    exact hfail ⟨hρa, hall⟩
  rcases hne_ex with ⟨ψ₁, h₁, hne⟩
  have hσ₁ : IsDensityMatrix (encryptAvg p U ρa (pureState ψ₁)) :=
    isDensityMatrix_encryptAvg U hρa
      (isDensityMatrix_pureState (norm_eq_one_of_mem_unentangledPureStates h₁))
  let hΔ := hσ₁.posSemidef.isHermitian.sub hσ₀.posSemidef.isHermitian
  refine ⟨ψ₁, h₁, helstromPOVM hΔ, ?_⟩
  rw [Game.advantage_measureDensity_helstromPOVM hσ₁ hσ₀]
  exact lt_of_le_of_ne (traceDistance_nonneg _ _)
    (Ne.symm fun h => hne ((traceDistance_eq_zero_iff _ _).mp h))

/-- If the key support size `|s| < 4ⁿ`, then no key distribution on `s` can hide all unentangled
`n`-qubit pure states: relative to any unit state `ψ₀`, some unentangled state `ψ₁` is
distinguished with strictly positive advantage by a two-outcome POVM. -/
theorem exists_distinguisher_of_card_lt_four_pow {α K κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    {s : Finset K} (hs : p.support ⊆ ↑s) (hlt : s.card < 4 ^ Fintype.card α)
    {ψ₀ : EuclideanSpace ℂ (α → Bool)} (hψ₀ : ‖ψ₀‖ = 1) :
    ∃ ψ₁ : EuclideanSpace ℂ (α → Bool),
      ∃ h₁ : ψ₁ ∈ unentangledPureStates α,
        ∃ M : POVM Bool ((α → Bool) × κ),
          0 < (Game.advantage
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₁))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState
                (norm_eq_one_of_mem_unentangledPureStates h₁))))
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₀))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))) : ℝ) :=
  exists_distinguisher_of_not_pqc hρa
    (fun ⟨_, hpqc⟩ => (not_le_of_gt hlt) (four_pow_card_le_of_unentangled hpqc hs)) hψ₀

/-- If the Shannon key entropy satisfies `H(p) < 2n`, then some unentangled `n`-qubit pure state
is distinguished from `ψ₀` with strictly positive POVM advantage. -/
theorem exists_distinguisher_of_entropy_lt_two_mul_card {α K κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    (hlt : Cslib.Probability.PMF.entropy p < 2 * (Fintype.card α : ℝ))
    {ψ₀ : EuclideanSpace ℂ (α → Bool)} (hψ₀ : ‖ψ₀‖ = 1) :
    ∃ ψ₁ : EuclideanSpace ℂ (α → Bool),
      ∃ h₁ : ψ₁ ∈ unentangledPureStates α,
        ∃ M : POVM Bool ((α → Bool) × κ),
          0 < (Game.advantage
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₁))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState
                (norm_eq_one_of_mem_unentangledPureStates h₁))))
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₀))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))) : ℝ) :=
  exists_distinguisher_of_not_pqc hρa
    (fun ⟨_, hpqc⟩ => (not_le_of_gt hlt) (two_mul_card_le_entropy_of_unentangled hpqc)) hψ₀

/-! ### Explicit `n`-bit bit-flip-only (`X^a`) attack achieving advantage `1` -/

/-- Key-averaged ciphertext using only the `n`-bit bit-flip pad `X^a` (half the key length of
full `2n`-bit QOTP). -/
noncomputable def pauliXOnlyAvg {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : OneTimePad.Op α) : OneTimePad.Op α :=
  (Fintype.card (α → Bool) : ℂ)⁻¹ •
    ∑ a : α → Bool, pauliXPow a * ρ * (pauliXPow a)ᴴ

/-- Matrix-entry formula for `pauliXOnlyAvg`. -/
theorem pauliXOnlyAvg_apply {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : OneTimePad.Op α) (y z : α → Bool) :
    pauliXOnlyAvg ρ y z =
      (Fintype.card (α → Bool) : ℂ)⁻¹ *
        ∑ a : α → Bool, (pauliXPow a * ρ * (pauliXPow a)ᴴ) y z := by
  simp [pauliXOnlyAvg]

/-- `pauliXOnlyAvg` maps density matrices to density matrices. -/
theorem isDensityMatrix_pauliXOnlyAvg {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : OneTimePad.Op α} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (pauliXOnlyAvg ρ) := by
  have heq : pauliXOnlyAvg ρ =
      ∑ a : α → Bool, ((uniformOfFintype (α → Bool) a).toReal : ℂ) •
        (pauliXPow a * ρ * (pauliXPow a)ᴴ) := by
    simp [pauliXOnlyAvg, Finset.smul_sum]
  rw [heq]
  exact isDensityMatrix_pmf_sum (uniformOfFintype (α → Bool)) _
    fun a => hρ.conj_unitary (pauliXPow_mem_unitaryGroup a)

private theorem norm_eq_one_of_norm_sq {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ (α → Bool))
    (hsq : ∀ z : α → Bool, ‖ψ.ofLp z‖ ^ 2 = (2 ^ Fintype.card α : ℝ)⁻¹) : ‖ψ‖ = 1 := by
  have h2 : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg ψ]

/-- Equal-superposition `n`-qubit state `|+⟩^{⊗ n}`. -/
noncomputable def plusAllVec (α : Type*) [Fintype α] : EuclideanSpace ℂ (α → Bool) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (2 ^ Fintype.card α : ℝ))⁻¹ : ℂ)

/-- Normalized `n`-qubit state with `|-⟩` on qubit `i₀` and `|+⟩` elsewhere. -/
noncomputable def minusAtVec {α : Type*} [Fintype α] (i₀ : α) :
    EuclideanSpace ℂ (α → Bool) :=
  WithLp.toLp 2 fun z =>
    (signVal (z i₀) : ℂ) * ((Real.sqrt (2 ^ Fintype.card α : ℝ))⁻¹ : ℂ)

/-- `plusAllVec α` is a unit vector. -/
theorem norm_plusAllVec (α : Type*) [Fintype α] [DecidableEq α] : ‖plusAllVec α‖ = 1 := by
  refine norm_eq_one_of_norm_sq (plusAllVec α) fun z => ?_
  have hr : 0 ≤ (2 ^ Fintype.card α : ℝ) := by positivity
  rw [show (plusAllVec α).ofLp z = (((Real.sqrt (2 ^ Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) by
      simp [plusAllVec],
    Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hr]

/-- `minusAtVec i₀` is a unit vector. -/
theorem norm_minusAtVec {α : Type*} [Fintype α] [DecidableEq α] (i₀ : α) :
    ‖minusAtVec i₀‖ = 1 := by
  refine norm_eq_one_of_norm_sq (minusAtVec i₀) fun z => ?_
  have hr : 0 ≤ (2 ^ Fintype.card α : ℝ) := by positivity
  have hs : |(signVal (z i₀) : ℝ)| = 1 := by cases z i₀ <;> simp [signVal]
  rw [show (minusAtVec i₀).ofLp z =
    (((signVal (z i₀) : ℝ) * (Real.sqrt (2 ^ Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) by
      simp [minusAtVec],
    Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt hr]

private theorem pauliXPow_conj_apply {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → Bool) (A : OneTimePad.Op α) (y z : α → Bool) :
    (pauliXPow a * A * (pauliXPow a)ᴴ) y z = A (y + a) (z + a) := by
  have h0 : pauliXPow a = pauliString a 0 := by rw [pauliString, pauliZPow_zero, Matrix.mul_one]
  rw [h0, pauliString_mul_mul_conjTranspose_apply]
  simp [signVal]

private theorem pauliXOnlyAvg_eq_self {α : Type*} [Fintype α] [DecidableEq α]
    {A : OneTimePad.Op α} (hinv : ∀ a : α → Bool, pauliXPow a * A * (pauliXPow a)ᴴ = A) :
    pauliXOnlyAvg A = A := by
  rw [pauliXOnlyAvg]
  simp_rw [hinv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

private theorem pauliXOnlyAvg_plusAllVec (α : Type*) [Fintype α] [DecidableEq α] :
    pauliXOnlyAvg (pureState (plusAllVec α)) = pureState (plusAllVec α) :=
  pauliXOnlyAvg_eq_self fun a => by
    ext y z
    rw [pauliXPow_conj_apply]
    simp [pureState_apply, plusAllVec]

private theorem pauliXOnlyAvg_minusAtVec {α : Type*} [Fintype α] [DecidableEq α] (i₀ : α) :
    pauliXOnlyAvg (pureState (minusAtVec i₀)) = pureState (minusAtVec i₀) :=
  pauliXOnlyAvg_eq_self fun a => by
    ext y z
    rw [pauliXPow_conj_apply]
    simp only [pureState_apply, minusAtVec, Pi.add_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    cases y i₀ <;> cases a i₀ <;> cases z i₀ <;>
      simp [show (false + false : Bool) = false by rfl, show (false + true : Bool) = true by rfl,
        show (true + false : Bool) = true by rfl, show (true + true : Bool) = false by rfl,
        signVal]

/-- Projective single-qubit `X`-basis measurement on qubit `i₀` (observable `X_{i₀}`). -/
noncomputable def hadamardBitPOVM {α : Type*} [Fintype α] [DecidableEq α] (i₀ : α) :
    POVM Bool (α → Bool) :=
  POVM.ofObservable (pauliXPow (Pi.single i₀ true))
    (pauliXPow_isHermitian _) (pauliXPow_mul_self _)

private theorem trace_pauliXPow_mul_pureState {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → Bool) (ψ : EuclideanSpace ℂ (α → Bool)) :
    (pauliXPow c * pureState ψ).trace = ∑ y : α → Bool, pureState ψ (y + c) y := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (y + c)
    (fun x _ hx => by simp [pauliXPow_apply, hx]) (by simp)]
  simp [pauliXPow_apply]

private theorem densityProb_hadamardBitPOVM_pureState {α : Type*} [Fintype α] [DecidableEq α]
    (i₀ : α) {ψ : EuclideanSpace ℂ (α → Bool)} (hψ : ‖ψ‖ = 1)
    (havg : pauliXOnlyAvg (pureState ψ) = pureState ψ) :
    (hadamardBitPOVM i₀).densityProb (pauliXOnlyAvg (pureState ψ)) true =
      (1 - (pauliXPow (Pi.single i₀ true) * pureState ψ).trace.re) / 2 := by
  rw [havg, hadamardBitPOVM, POVM.densityProb, POVM.ofObservable_effect, Bool.cond_true,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
    (isDensityMatrix_pureState hψ).trace_eq_one]
  simp [Complex.mul_re]
  ring

/-- Measuring `pauliXOnlyAvg (pureState (plusAllVec α))` vs
`pauliXOnlyAvg (pureState (minusAtVec i₀))` with `hadamardBitPOVM i₀` achieves exact
distinguishing advantage `1`. -/
theorem advantage_pauliXOnlyAvg_hadamardBitPOVM {α : Type*} [Fintype α] [DecidableEq α]
    (i₀ : α) :
    (Game.advantage
      ((hadamardBitPOVM i₀).measureDensity (pauliXOnlyAvg (pureState (plusAllVec α)))
        (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec α))))
      ((hadamardBitPOVM i₀).measureDensity (pauliXOnlyAvg (pureState (minusAtVec i₀)))
        (isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_minusAtVec i₀)))) : ℝ) =
      1 := by
  have htr_plus : (pauliXPow (Pi.single i₀ true) * pureState (plusAllVec α)).trace = 1 := by
    rw [trace_pauliXPow_mul_pureState]
    have hcongr : ∑ y : α → Bool, pureState (plusAllVec α) (y + Pi.single i₀ true) y =
        ∑ y : α → Bool, pureState (plusAllVec α) y y :=
      Finset.sum_congr rfl fun y _ => by simp [pureState_apply, plusAllVec]
    exact hcongr.trans (isDensityMatrix_pureState (norm_plusAllVec α)).trace_eq_one
  have htr_minus : (pauliXPow (Pi.single i₀ true) * pureState (minusAtVec i₀)).trace = -1 := by
    rw [trace_pauliXPow_mul_pureState]
    have hterm : ∀ y : α → Bool,
        pureState (minusAtVec i₀) (y + Pi.single i₀ true) y = -pureState (minusAtVec i₀) y y :=
      fun y => by cases hy : y i₀ <;>
        simp [pureState_apply, minusAtVec, Pi.add_apply, Pi.single_eq_same, hy,
          show (false + true : Bool) = true by rfl, show (true + true : Bool) = false by rfl,
          signVal]
    simp_rw [hterm, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (isDensityMatrix_pureState (norm_minusAtVec i₀)).trace_eq_one
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    POVM.measureDensity_apply, POVM.measureDensity_apply,
    densityProb_hadamardBitPOVM_pureState i₀ (norm_plusAllVec α) (pauliXOnlyAvg_plusAllVec α),
    densityProb_hadamardBitPOVM_pureState i₀ (norm_minusAtVec i₀) (pauliXOnlyAvg_minusAtVec i₀),
    htr_plus, htr_minus]
  norm_num

end Cslib.Crypto.Protocols.Quantum
