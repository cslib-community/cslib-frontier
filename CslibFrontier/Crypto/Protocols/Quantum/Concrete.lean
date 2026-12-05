/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound
public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.Divergence
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Quantum.DensityMatrix.Product
import CslibFrontier.Probability.PMF.ToReal

/-!
# Concrete POVM Security and Lower Bounds for Quantum Channels

This module gives an operational `Game.IndistinguishableWithin` formulation of eavesdropper
security for quantum channels over two-outcome POVM measurements (`POVM.measureDensity`):

* `povmGame`: Boolean distinguishing experiment obtained by measuring a quantum state with a
  two-outcome POVM `M : POVM Bool ι`.
* Trace-distance optimality (`advantage_measureDensity_le_traceDistance`,
  `advantage_measureDensity_helstromPOVM`, `indistinguishableWithin_povmGame_of_traceDistance_le`):
  every two-outcome POVM achieves distinguishing advantage at most `traceDistance ρ σ`, with
  equality at `helstromPOVM`.
* Unconditional concrete security for the `2n`-bit quantum one-time pad
  (`qotp_indistinguishableWithin`) and with an entangled reference system
  (`qotpWith_indistinguishableWithin`), achieving zero distinguishing advantage against arbitrary
  POVM budgets `Within`.
* Operational impossibility bounds for sub-`4ⁿ` key supports and sub-`2n`-bit key entropy
  (`exists_distinguisher_of_card_lt_four_pow`, `exists_distinguisher_of_entropy_lt_two_mul_card`,
  `not_pqc_indistinguishableWithin_of_card_lt`, `not_pqc_indistinguishableWithin_of_entropy_lt`)
  via `helstromPOVM`.
* Explicit `n`-bit bit-flip-only (`X^a`) attack (`pauliXOnlyAvg`, `hadamardBitPOVM`,
  `advantage_pauliXOnlyAvg_hadamardBitPOVM`, `not_pauliXOnlyAvg_indistinguishableWithin`):
  using only `n` random bits leaves `|+⟩^{⊗ n}` and `|-⟩_{i₀} ⊗ |+⟩^{⊗ ...}` perfectly
  distinguishable with exact advantage `1`.
-/

public section

namespace Cslib.Crypto.Protocols.Quantum

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Probability.PMF
open scoped ComplexOrder Kronecker NNReal

/-! ### Operational POVM distinguishing game and trace-distance characterization -/

/-- Operational Boolean distinguishing game induced by measuring `ρ n` with `M : POVM Bool ι`. -/
@[expose] noncomputable def povmGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℕ → Matrix ι ι ℂ) (hρ : ∀ n, IsDensityMatrix (ρ n)) (M : POVM Bool ι) (n : ℕ) :
    Game :=
  M.measureDensity (ρ n) (hρ n)

private theorem coe_advantage_measureDensity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (Game.advantage (M.measureDensity ρ hρ) (M.measureDensity σ hσ) : ℝ) =
      (1 / 2 : ℝ) * ∑ b : Bool, |M.densityProb ρ b - M.densityProb σ b| := by
  have htr_ρ : M.densityProb ρ true = ((M.measureDensity ρ hρ true)).toReal := by
    rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal (M.densityProb_nonneg hρ.posSemidef true)]
  have htr_σ : M.densityProb σ true = ((M.measureDensity σ hσ true)).toReal := by
    rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal (M.densityProb_nonneg hσ.posSemidef true)]
  have hsum_ρ := M.sum_densityProb ρ
  have hsum_σ := M.sum_densityProb σ
  rw [hρ.trace_eq_one, Complex.one_re, Fintype.sum_bool] at hsum_ρ
  rw [hσ.trace_eq_one, Complex.one_re, Fintype.sum_bool] at hsum_σ
  have hfalse : M.densityProb ρ false - M.densityProb σ false =
      -(M.densityProb ρ true - M.densityProb σ true) := by linarith
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, ← htr_ρ, ← htr_σ,
    Fintype.sum_bool, hfalse, abs_neg]
  ring

/-- Every two-outcome POVM measurement distinguishes `ρ` from `σ` with advantage at most
`traceDistance ρ σ`. -/
theorem advantage_measureDensity_le_traceDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (Game.advantage (M.measureDensity ρ hρ) (M.measureDensity σ hσ) : ℝ) ≤
      traceDistance ρ σ := by
  rw [coe_advantage_measureDensity_eq M hρ hσ]
  exact M.half_sum_abs_densityProb_sub_le_traceDistance ρ σ

/-- The Helstrom projective measurement `helstromPOVM` attains exact distinguishing advantage
`traceDistance ρ σ`. -/
theorem advantage_measureDensity_helstromPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    (Game.advantage ((helstromPOVM hΔ).measureDensity ρ hρ)
      ((helstromPOVM hΔ).measureDensity σ hσ) : ℝ) = traceDistance ρ σ := by
  intro hΔ
  rw [coe_advantage_measureDensity_eq (helstromPOVM hΔ) hρ hσ]
  have htr : ρ.trace.re = σ.trace.re := by rw [hρ.trace_eq_one, hσ.trace_eq_one]
  exact helstromPOVM_half_sum_abs_densityProb_sub hΔ htr

/-- Distinct Hermitian matrices have strictly positive trace distance. -/
theorem traceDistance_pos_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hne : ρ ≠ σ) :
    0 < traceDistance ρ σ := by
  refine lt_of_le_of_ne (traceDistance_nonneg ρ σ) (fun heq => hne ?_)
  have hΔ : (ρ - σ).IsHermitian := hρ.sub hσ
  have hnorm : (ρ - σ).traceNorm = 0 := by
    have : traceDistance ρ σ = (ρ - σ).traceNorm / 2 := rfl
    linarith [heq.symm]
  rw [hΔ.traceNorm_eq_sum_abs_eigenvalues,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)] at hnorm
  have hdiag : (diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) : Matrix ι ι ℂ) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hi : hΔ.eigenvalues i = 0 := abs_eq_zero.mp (hnorm i (Finset.mem_univ i))
      simp [hi]
    · simp [hij]
  have hconj := hΔ.conjStarAlgAut_star_eigenvectorUnitary
  rw [hdiag, Unitary.conjStarAlgAut_apply] at hconj
  let U : Matrix ι ι ℂ := (hΔ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU₁ : U * star U = 1 := Unitary.coe_mul_star_self hΔ.eigenvectorUnitary
  have hconj' : star U * (ρ - σ) * U = 0 := by
    simpa [U, Unitary.coe_star] using hconj
  have hzero : ρ - σ = 0 := by
    calc ρ - σ = (U * star U) * (ρ - σ) * (U * star U) := by simp [hU₁]
      _ = U * (star U * (ρ - σ) * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * 0 * star U := by rw [hconj']
      _ = 0 := by simp
  exact sub_eq_zero.mp hzero

/-- Trace-distance bounds yield `Game.IndistinguishableWithin` over arbitrary two-outcome POVM
budgets `Within`. -/
theorem indistinguishableWithin_povmGame_of_traceDistance_le {ι Resource : Type*}
    [Fintype ι] [DecidableEq ι] {ρ σ : ℕ → Matrix ι ι ℂ}
    (hρ : ∀ n, IsDensityMatrix (ρ n)) (hσ : ∀ n, IsDensityMatrix (σ n))
    {Within : ℕ → Resource → POVM Bool ι → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hle : ∀ n r, traceDistance (ρ n) (σ n) ≤ ε n r) :
    Game.IndistinguishableWithin (povmGame ρ hρ) (povmGame σ hσ) Within ε := by
  intro n r M _
  change (Game.advantage (M.measureDensity (ρ n) (hρ n))
    (M.measureDensity (σ n) (hσ n)) : ℝ) ≤ ε n r
  exact (advantage_measureDensity_le_traceDistance M (hρ n) (hσ n)).trans (hle n r)

/-- Equal state families are unconditionally indistinguishable with zero error across arbitrary
POVM budgets. -/
theorem indistinguishableWithin_povmGame_zero_of_eq {ι Resource : Type*}
    [Fintype ι] [DecidableEq ι] {ρ σ : ℕ → Matrix ι ι ℂ}
    (hρ : ∀ n, IsDensityMatrix (ρ n)) (hσ : ∀ n, IsDensityMatrix (σ n))
    (Within : ℕ → Resource → POVM Bool ι → Prop) (heq : ∀ n, ρ n = σ n) :
    Game.IndistinguishableWithin (povmGame ρ hρ) (povmGame σ hσ) Within (fun _ _ => 0) := by
  intro n _ M _
  change Game.advantage (M.measureDensity (ρ n) (hρ n)) (M.measureDensity (σ n) (hσ n)) ≤ 0
  have hpmf : M.measureDensity (ρ n) (hρ n) = M.measureDensity (σ n) (hσ n) := by
    congr 1; exact heq n
  rw [hpmf, Game.advantage_self]

/-! ### Density-matrix preservation helpers and QOTP concrete privacy -/

private theorem isDensityMatrix_sum_smul {ι K : Type*} [Fintype ι] [Fintype K]
    (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k : K, w k = 1)
    (σ : K → Matrix ι ι ℂ) (hσ : ∀ k, IsDensityMatrix (σ k)) :
    IsDensityMatrix (∑ k : K, (w k : ℂ) • σ k) where
  posSemidef := by
    refine Finset.sum_induction (fun k => (w k : ℂ) • σ k) (fun M => M.PosSemidef)
      (fun _ _ h₁ h₂ => h₁.add h₂) PosSemidef.zero fun k _ => ?_
    exact (hσ k).posSemidef.smul (Complex.nonneg_iff.2 ⟨hw k, rfl⟩)
  trace_eq_one := by
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, smul_eq_mul, fun k => (hσ k).trace_eq_one, mul_one,
      ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- Key-averaged channels `KeyLowerBound.encryptAvg` map density matrices to density matrices. -/
theorem isDensityMatrix_encryptAvg {ι K κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    (U : K → unitaryGroup (ι × κ) ℂ) {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    {M : Matrix ι ι ℂ} (hM : IsDensityMatrix M) :
    IsDensityMatrix (encryptAvg p U ρa M) := by
  have hp1 : ∑ k : K, p k = 1 := by
    have hts := p.tsum_coe
    rwa [tsum_fintype] at hts
  have hsum : ∑ k : K, (p k).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun k _ => p.apply_ne_top k), hp1, ENNReal.toReal_one]
  refine isDensityMatrix_sum_smul (fun k => (p k).toReal) (fun _ => ENNReal.toReal_nonneg)
    hsum _ fun k => ?_
  exact (hM.kronecker hρa).conj_unitary (U k).property

/-- Key-averaged QOTP ciphertexts of density matrices are density matrices. -/
theorem isDensityMatrix_averageCiphertext {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : OneTimePad.Op ι} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (OneTimePad.averageCiphertext ρ) := by
  have heq : OneTimePad.averageCiphertext ρ =
      ∑ k : (ι → Bool) × (ι → Bool),
        (((Fintype.card ((ι → Bool) × (ι → Bool)) : ℝ)⁻¹ : ℝ) : ℂ) •
          OneTimePad.encrypt k ρ := by
    rw [OneTimePad.averageCiphertext_def, Finset.smul_sum]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [heq]
  have hcard : 0 < (Fintype.card ((ι → Bool) × (ι → Bool)) : ℝ) := by positivity
  refine isDensityMatrix_sum_smul _ (fun _ => by positivity) ?_ _
    (OneTimePad.isDensityMatrix_encrypt hρ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

/-- Joint key-averaged QOTP ciphertexts (with a reference system `κ`) are density matrices. -/
theorem isDensityMatrix_averageCiphertextWith {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (OneTimePad.averageCiphertextWith ρ) := by
  rw [OneTimePad.averageCiphertextWith_eq]
  have hmax : IsDensityMatrix ((2 ^ Fintype.card ι : ℂ)⁻¹ • (1 : OneTimePad.Op ι)) := by
    have hinv : (2 ^ Fintype.card ι : ℂ)⁻¹ = (((2 ^ Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    refine ⟨?_, ?_⟩
    · rw [hinv]
      exact PosSemidef.one.smul
        (Complex.nonneg_iff.2 ⟨inv_nonneg.2 (pow_nonneg zero_le_two _), rfl⟩)
    · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
      push_cast
      have h2 : (2 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
      exact inv_mul_cancel₀ h2
  exact hmax.kronecker hρ.partialTraceLeft

/-- **Unconditional concrete QOTP security**: for any two `n`-qubit state families `ρ, σ` and
any two-outcome POVM budget `Within`, the `2n`-bit QOTP achieves zero distinguishing advantage. -/
theorem qotp_indistinguishableWithin {ι Resource : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : ℕ → OneTimePad.Op ι) (hρ : ∀ n, IsDensityMatrix (ρ n))
    (hσ : ∀ n, IsDensityMatrix (σ n))
    (Within : ℕ → Resource → POVM Bool (ι → Bool) → Prop) :
    Game.IndistinguishableWithin
      (povmGame (fun n => OneTimePad.averageCiphertext (ρ n))
        fun n => isDensityMatrix_averageCiphertext (hρ n))
      (povmGame (fun n => OneTimePad.averageCiphertext (σ n))
        fun n => isDensityMatrix_averageCiphertext (hσ n))
      Within (fun _ _ => 0) :=
  indistinguishableWithin_povmGame_zero_of_eq _ _ Within fun n =>
    OneTimePad.averageCiphertext_eq_averageCiphertext (hρ n) (hσ n)

/-- **Concrete QOTP security with an entangled reference system**: plaintexts with matching
reference reduced states are unconditionally indistinguishable against arbitrary joint POVMs. -/
theorem qotpWith_indistinguishableWithin {ι κ Resource : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : ℕ → Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ)
    (hρ : ∀ n, IsDensityMatrix (ρ n)) (hσ : ∀ n, IsDensityMatrix (σ n))
    (href : ∀ n, partialTraceLeft (ρ n) = partialTraceLeft (σ n))
    (Within : ℕ → Resource → POVM Bool ((ι → Bool) × κ) → Prop) :
    Game.IndistinguishableWithin
      (povmGame (fun n => OneTimePad.averageCiphertextWith (ρ n))
        fun n => isDensityMatrix_averageCiphertextWith (hρ n))
      (povmGame (fun n => OneTimePad.averageCiphertextWith (σ n))
        fun n => isDensityMatrix_averageCiphertextWith (hσ n))
      Within (fun _ _ => 0) :=
  indistinguishableWithin_povmGame_zero_of_eq _ _ Within fun n =>
    OneTimePad.averageCiphertextWith_eq_of_partialTraceLeft_eq (href n)

/-! ### Operational key-size and entropy impossibility bounds -/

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
  rw [advantage_measureDensity_helstromPOVM hσ₁ hσ₀]
  exact traceDistance_pos_of_ne hσ₁.posSemidef.isHermitian hσ₀.posSemidef.isHermitian hne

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
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))) : ℝ) := by
  refine exists_distinguisher_of_not_pqc hρa (fun ⟨ρ₀, hpqc⟩ => ?_) hψ₀
  exact (not_le_of_gt hlt) (four_pow_card_le_of_unentangled hpqc hs)

/-- If the Shannon key entropy satisfies `H(p) < 2n`, then some unentangled `n`-qubit pure state
is distinguished from `ψ₀` with strictly positive POVM advantage. -/
theorem exists_distinguisher_of_entropy_lt_two_mul_card {α K κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    (hlt : entropy p < 2 * (Fintype.card α : ℝ))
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
  refine exists_distinguisher_of_not_pqc hρa (fun ⟨ρ₀, hpqc⟩ => ?_) hψ₀
  exact (not_le_of_gt hlt) (two_mul_card_le_entropy_of_unentangled hpqc)

private theorem not_pqc_indistinguishableWithin_of_witness {α K κ Resource : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    {ψ₀ : EuclideanSpace ℂ (α → Bool)} (hψ₀ : ‖ψ₀‖ = 1)
    (hwit : ∃ ψ₁ : EuclideanSpace ℂ (α → Bool),
      ∃ h₁ : ψ₁ ∈ unentangledPureStates α,
        ∃ M : POVM Bool ((α → Bool) × κ),
          0 < (Game.advantage
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₁))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState
                (norm_eq_one_of_mem_unentangledPureStates h₁))))
            (M.measureDensity (encryptAvg p U ρa (pureState ψ₀))
              (isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))) : ℝ))
    {Within : ℕ → Resource → POVM Bool ((α → Bool) × κ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hε : ε n r = 0)
    (hhelstrom : ∀ σ₁ σ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ,
      (hΔ : (σ₁ - σ₀).IsHermitian) → Within n r (helstromPOVM hΔ)) :
    ¬ ∀ (ψ₁ : EuclideanSpace ℂ (α → Bool)) (h₁ : ψ₁ ∈ unentangledPureStates α),
      Game.IndistinguishableWithin
        (povmGame (fun _ => encryptAvg p U ρa (pureState ψ₁))
          fun _ => isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState
            (norm_eq_one_of_mem_unentangledPureStates h₁)))
        (povmGame (fun _ => encryptAvg p U ρa (pureState ψ₀))
          fun _ => isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))
        Within ε := by
  intro hall
  obtain ⟨ψ₁, h₁, M, hpos⟩ := hwit
  have hσ₁ : IsDensityMatrix (encryptAvg p U ρa (pureState ψ₁)) :=
    isDensityMatrix_encryptAvg U hρa
      (isDensityMatrix_pureState (norm_eq_one_of_mem_unentangledPureStates h₁))
  have hσ₀ : IsDensityMatrix (encryptAvg p U ρa (pureState ψ₀)) :=
    isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀)
  let hΔ := hσ₁.posSemidef.isHermitian.sub hσ₀.posSemidef.isHermitian
  have hadv := (hall ψ₁ h₁) n r (helstromPOVM hΔ) (hhelstrom _ _ hΔ)
  change (Game.advantage ((helstromPOVM hΔ).measureDensity _ hσ₁)
    ((helstromPOVM hΔ).measureDensity _ hσ₀) : ℝ) ≤ ε n r at hadv
  rw [advantage_measureDensity_helstromPOVM hσ₁ hσ₀, hε, NNReal.coe_zero] at hadv
  have hle : (Game.advantage (M.measureDensity _ hσ₁)
      (M.measureDensity _ hσ₀) : ℝ) ≤ traceDistance
      (encryptAvg p U ρa (pureState ψ₁)) (encryptAvg p U ρa (pureState ψ₀)) :=
    advantage_measureDensity_le_traceDistance M hσ₁ hσ₀
  linarith

/-- Under any POVM resource budget `Within` admitting projective Helstrom measurements, a key
support smaller than `4ⁿ` cannot achieve zero-error `Game.IndistinguishableWithin` across all
unentangled `n`-qubit pure states. -/
theorem not_pqc_indistinguishableWithin_of_card_lt {α K κ Resource : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    {s : Finset K} (hs : p.support ⊆ ↑s) (hlt : s.card < 4 ^ Fintype.card α)
    {ψ₀ : EuclideanSpace ℂ (α → Bool)} (hψ₀ : ‖ψ₀‖ = 1)
    {Within : ℕ → Resource → POVM Bool ((α → Bool) × κ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hε : ε n r = 0)
    (hhelstrom : ∀ σ₁ σ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ,
      (hΔ : (σ₁ - σ₀).IsHermitian) → Within n r (helstromPOVM hΔ)) :
    ¬ ∀ (ψ₁ : EuclideanSpace ℂ (α → Bool)) (h₁ : ψ₁ ∈ unentangledPureStates α),
      Game.IndistinguishableWithin
        (povmGame (fun _ => encryptAvg p U ρa (pureState ψ₁))
          fun _ => isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState
            (norm_eq_one_of_mem_unentangledPureStates h₁)))
        (povmGame (fun _ => encryptAvg p U ρa (pureState ψ₀))
          fun _ => isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))
        Within ε :=
  not_pqc_indistinguishableWithin_of_witness hρa hψ₀
    (exists_distinguisher_of_card_lt_four_pow hρa hs hlt hψ₀) hε hhelstrom

/-- Under any POVM resource budget `Within` admitting projective Helstrom measurements, Shannon key
entropy `H(p) < 2n` cannot achieve zero-error `Game.IndistinguishableWithin` across all
unentangled `n`-qubit pure states. -/
theorem not_pqc_indistinguishableWithin_of_entropy_lt {α K κ Resource : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype κ] [DecidableEq κ] {p : PMF K}
    {U : K → unitaryGroup ((α → Bool) × κ) ℂ} {ρa : Matrix κ κ ℂ} (hρa : IsDensityMatrix ρa)
    (hlt : entropy p < 2 * (Fintype.card α : ℝ))
    {ψ₀ : EuclideanSpace ℂ (α → Bool)} (hψ₀ : ‖ψ₀‖ = 1)
    {Within : ℕ → Resource → POVM Bool ((α → Bool) × κ) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hε : ε n r = 0)
    (hhelstrom : ∀ σ₁ σ₀ : Matrix ((α → Bool) × κ) ((α → Bool) × κ) ℂ,
      (hΔ : (σ₁ - σ₀).IsHermitian) → Within n r (helstromPOVM hΔ)) :
    ¬ ∀ (ψ₁ : EuclideanSpace ℂ (α → Bool)) (h₁ : ψ₁ ∈ unentangledPureStates α),
      Game.IndistinguishableWithin
        (povmGame (fun _ => encryptAvg p U ρa (pureState ψ₁))
          fun _ => isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState
            (norm_eq_one_of_mem_unentangledPureStates h₁)))
        (povmGame (fun _ => encryptAvg p U ρa (pureState ψ₀))
          fun _ => isDensityMatrix_encryptAvg U hρa (isDensityMatrix_pureState hψ₀))
        Within ε :=
  not_pqc_indistinguishableWithin_of_witness hρa hψ₀
    (exists_distinguisher_of_entropy_lt_two_mul_card hρa hlt hψ₀) hε hhelstrom

/-! ### Explicit `n`-bit bit-flip-only (`X^a`) attack achieving advantage `1` -/

/-- Key-averaged ciphertext using only the `n`-bit bit-flip pad `X^a` (half the key length of
full `2n`-bit QOTP). -/
@[expose] noncomputable def pauliXOnlyAvg {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : OneTimePad.Op α) : OneTimePad.Op α :=
  (Fintype.card (α → Bool) : ℂ)⁻¹ •
    ∑ a : α → Bool, pauliXPow a * ρ * (pauliXPow a)ᴴ

/-- `pauliXOnlyAvg` maps density matrices to density matrices. -/
theorem isDensityMatrix_pauliXOnlyAvg {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : OneTimePad.Op α} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (pauliXOnlyAvg ρ) := by
  have heq : pauliXOnlyAvg ρ =
      ∑ a : α → Bool, (((Fintype.card (α → Bool) : ℝ)⁻¹ : ℝ) : ℂ) •
        (pauliXPow a * ρ * (pauliXPow a)ᴴ) := by
    rw [pauliXOnlyAvg, Finset.smul_sum]
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [heq]
  have hcard : 0 < (Fintype.card (α → Bool) : ℝ) := by positivity
  refine isDensityMatrix_sum_smul _ (fun _ => by positivity) ?_ _ fun a => ?_
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  · exact hρ.conj_unitary (pauliXPow_mem_unitaryGroup a)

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
@[expose] noncomputable def plusAllVec (α : Type*) [Fintype α] : EuclideanSpace ℂ (α → Bool) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (2 ^ Fintype.card α : ℝ))⁻¹ : ℂ)

/-- Normalized `n`-qubit state with `|-⟩` on qubit `i₀` and `|+⟩` elsewhere. -/
@[expose] noncomputable def minusAtVec {α : Type*} [Fintype α] (i₀ : α) :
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
theorem norm_minusAtVec {α : Type*} [Fintype α] [DecidableEq α] (i₀ : α) : ‖minusAtVec i₀‖ = 1 := by
  refine norm_eq_one_of_norm_sq (minusAtVec i₀) fun z => ?_
  have hr : 0 ≤ (2 ^ Fintype.card α : ℝ) := by positivity
  have hs : |(signVal (z i₀) : ℝ)| = 1 := by cases z i₀ <;> simp [signVal]
  rw [show (minusAtVec i₀).ofLp z =
    (((signVal (z i₀) : ℝ) * (Real.sqrt (2 ^ Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) by
      simp [minusAtVec],
    Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
    inv_pow, Real.sq_sqrt hr]

private theorem pauliXPow_mul_pauliXPow_conj_apply {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → Bool) (A : OneTimePad.Op α) (y z : α → Bool) :
    (pauliXPow a * A * (pauliXPow a)ᴴ) y z = A (y + a) (z + a) := by
  rw [(pauliXPow_isHermitian a).eq]
  have hL : ∀ w, (pauliXPow a * A) y w = A (y + a) w := fun w => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (y + a) (fun x _ hx => by
      simp [pauliXPow_apply, hx]) (by simp)]
    simp [pauliXPow_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single (z + a) (fun w _ hw => by
    have hne : ¬ (z = w + a) := fun h => hw (by subst h; simp)
    simp [pauliXPow_apply, hne]) (by simp)]
  simp [hL, pauliXPow_apply]

/-- `pauliXOnlyAvg` leaves `pureState (plusAllVec α)` unchanged. -/
theorem pauliXOnlyAvg_plusAllVec (α : Type*) [Fintype α] [DecidableEq α] :
    pauliXOnlyAvg (pureState (plusAllVec α)) = pureState (plusAllVec α) := by
  have hinv : ∀ a : α → Bool,
      pauliXPow a * pureState (plusAllVec α) * (pauliXPow a)ᴴ = pureState (plusAllVec α) := by
    intro a
    ext y z
    rw [pauliXPow_mul_pauliXPow_conj_apply]
    simp [pureState_apply, plusAllVec]
  rw [pauliXOnlyAvg]
  simp_rw [hinv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcard : (Fintype.card (α → Bool) : ℂ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hcard, one_smul]

/-- `pauliXOnlyAvg` leaves `pureState (minusAtVec i₀)` unchanged. -/
theorem pauliXOnlyAvg_minusAtVec {α : Type*} [Fintype α] [DecidableEq α] (i₀ : α) :
    pauliXOnlyAvg (pureState (minusAtVec i₀)) = pureState (minusAtVec i₀) := by
  have hinv : ∀ a : α → Bool,
      pauliXPow a * pureState (minusAtVec i₀) * (pauliXPow a)ᴴ = pureState (minusAtVec i₀) := by
    intro a
    ext y z
    rw [pauliXPow_mul_pauliXPow_conj_apply]
    simp only [pureState_apply, minusAtVec, Pi.add_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    cases y i₀ <;> cases a i₀ <;> cases z i₀ <;>
      simp [show (false + false : Bool) = false by rfl, show (false + true : Bool) = true by rfl,
        show (true + false : Bool) = true by rfl, show (true + true : Bool) = false by rfl,
        signVal]
  rw [pauliXOnlyAvg]
  simp_rw [hinv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcard : (Fintype.card (α → Bool) : ℂ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hcard, one_smul]

/-- Projective single-qubit `X`-basis measurement on qubit `i₀` (observable `X_{i₀}`). -/
@[expose] noncomputable def hadamardBitPOVM {α : Type*} [Fintype α] [DecidableEq α] (i₀ : α) :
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
    rw [hcongr]
    exact (isDensityMatrix_pureState (norm_plusAllVec α)).trace_eq_one
  have htr_minus : (pauliXPow (Pi.single i₀ true) * pureState (minusAtVec i₀)).trace = -1 := by
    rw [trace_pauliXPow_mul_pureState]
    have hterm : ∀ y : α → Bool,
        pureState (minusAtVec i₀) (y + Pi.single i₀ true) y = -pureState (minusAtVec i₀) y y := by
      intro y
      cases hy : y i₀ <;>
        simp [pureState_apply, minusAtVec, Pi.add_apply, Pi.single_eq_same, hy,
          show (false + true : Bool) = true by rfl, show (true + true : Bool) = false by rfl,
          signVal]
    simp_rw [hterm, Finset.sum_neg_distrib]
    have htr : ∑ y : α → Bool, pureState (minusAtVec i₀) y y = 1 :=
      (isDensityMatrix_pureState (norm_minusAtVec i₀)).trace_eq_one
    rw [htr]
  have hp_plus : (hadamardBitPOVM i₀).densityProb
      (pauliXOnlyAvg (pureState (plusAllVec α))) true = 0 := by
    rw [pauliXOnlyAvg_plusAllVec, POVM.densityProb, hadamardBitPOVM, POVM.ofObservable_effect,
      Bool.cond_true, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_sub, (isDensityMatrix_pureState (norm_plusAllVec α)).trace_eq_one, htr_plus]
    simp
  have hp_minus : (hadamardBitPOVM i₀).densityProb
      (pauliXOnlyAvg (pureState (minusAtVec i₀))) true = 1 := by
    rw [pauliXOnlyAvg_minusAtVec, POVM.densityProb, hadamardBitPOVM, POVM.ofObservable_effect,
      Bool.cond_true, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_sub, (isDensityMatrix_pureState (norm_minusAtVec i₀)).trace_eq_one, htr_minus]
    norm_num [smul_eq_mul]
  have h1 := isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec α))
  have h2 := isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_minusAtVec i₀))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  have he1 : ((hadamardBitPOVM i₀).measureDensity _ h1 true).toReal = 0 := by
    rw [POVM.measureDensity_apply, hp_plus, ENNReal.ofReal_zero, ENNReal.toReal_zero]
  have he2 : ((hadamardBitPOVM i₀).measureDensity _ h2 true).toReal = 1 := by
    rw [POVM.measureDensity_apply, hp_minus, ENNReal.ofReal_one, ENNReal.toReal_one]
  rw [he1, he2]
  norm_num

/-- Any POVM budget `Within` admitting `hadamardBitPOVM i₀` breaks `n`-bit `X^a`-only QOTP
for every error bound `ε n r < 1`. -/
theorem not_pauliXOnlyAvg_indistinguishableWithin {α Resource : Type*}
    [Fintype α] [DecidableEq α] (i₀ : α)
    {Within : ℕ → Resource → POVM Bool (α → Bool) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : Within n r (hadamardBitPOVM i₀)) (hlt : (ε n r : ℝ) < 1) :
    ¬ Game.IndistinguishableWithin
      (povmGame (fun _ => pauliXOnlyAvg (pureState (plusAllVec α)))
        fun _ => isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_plusAllVec α)))
      (povmGame (fun _ => pauliXOnlyAvg (pureState (minusAtVec i₀)))
        fun _ => isDensityMatrix_pauliXOnlyAvg (isDensityMatrix_pureState (norm_minusAtVec i₀)))
      Within ε := by
  intro hsec
  have hadv := hsec n r (hadamardBitPOVM i₀) hw
  have h1 := advantage_pauliXOnlyAvg_hadamardBitPOVM i₀
  change (Game.advantage ((hadamardBitPOVM i₀).measureDensity _ _)
    ((hadamardBitPOVM i₀).measureDensity _ _) : ℝ) ≤ ε n r at hadv
  linarith

end Cslib.Crypto.Protocols.Quantum
