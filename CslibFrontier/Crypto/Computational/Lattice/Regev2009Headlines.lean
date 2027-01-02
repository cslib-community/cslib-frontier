/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Quantum
public import CslibFrontier.Crypto.Computational.LWE.WidthSweep
public import CslibFrontier.Crypto.Computational.Lattice.QuantumLatticeHardness
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample

import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumDecisionLWE
import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumOracleReduction
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Probability.PMF.Bind

/-!
# Rank-Indexed Regev (2009) Worst-Case to Average-Case LWE Headlines

Rank-indexed (`n = id`) headline corollaries for Oded Regev's worst-case to average-case quantum
lattice reductions ([Regev2009], May 2, 2009 author PDF,
`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), closing `#23186` by composing the post-quantum
single-width search-LWE reductions (`RegevQuantumOracleReduction`), the post-quantum prime
search-to-decision reductions (`SearchToDecision.Quantum`, `RegevQuantumDecisionLWE`), and the
quantum worst-case lattice hardness predicates (`QuantumLatticeHardness`).

Indexing directly by lattice rank `n = id` discharges the super-logarithmic rank growth premise
(`∀ c, ∀ᶠ n, c * Nat.log 2 (n + 1) ≤ n`) automatically and eliminates sample-count / inverse-gap
logarithmic drift across all three approximation regimes:

1. **Constructive fixed-adversary `SIVP_{O(n √(log n) / α)}`:** for any fixed polynomial-time
   search or decision LWE adversary, there exists a fixed constant `C > 0` (depending only on the
   adversary's polynomial sample-count and inverse-success degree) and a single uniform
   `IsHybridQPTOn` algorithm solving `SIVP_{C * n * √(log (n + 2)) / √(alphaSq n)}` with
   probability at least `2 / 3` on every full-rank integer lattice `B ∈ ℤ^{n × n}`.
2. **Contrapositive `WorstCaseQuantumSIVPHard` at `ω(n √(log n) / α) = Õ(n / α)`:** for every
   schedule `γ` satisfying `∀ C : ℝ, ∀ᶠ n, C * n * √(log (n + 2)) ≤ √(alphaSq n) * γ n` (matching
   [Regev2009] Lemma 2.12, p. 17, and `MR07Asymptotic.SISEll2_of_worstCaseSIVPHard`),
   `WorstCaseQuantumSIVPHard id γ` implies `PrimeLWE.QuantumPrimeDecisionLWE id m q` (and hence
   classical `PrimeLWE.PrimeDecisionLWE` via `QuantumPrimeDecisionLWE.toPrimeDecisionLWE`).
3. **Fixed-constant `GapSVP_{O(n / α)}`:** constructive reductions solve
   `GapSVP_{16 * n / √(alphaSq n)}` directly with no logarithmic factor, and
   `GapSVP.WorstCaseQuantumHard id γ` implies `PrimeLWE.QuantumPrimeDecisionLWE id m q` for every
   `γ` eventually satisfying `16 * n ≤ √(alphaSq n) * γ n`.

## Source correspondence and accepted model boundaries (`[Regev2009]`, May 2, 2009 author PDF)

* **Theorem 3.1 (p. 18):** `exists_hybridQPT_dgs_of_quantumTorusLWE_rank` reduces `DGS` to a
  single-width `1 / poly`-success quantum search-LWE solver on finite-precision fine-grid torus
  samples (`torusGridGaussian (q n) (g n) √(alphaSq n)` on `ZMod (q n * 2 ^ g n)`, matching
  [Regev2009] §2, p. 13 precision `≤ 2 ^ (-poly(n))`) for arbitrary binary polynomial-time integer
  moduli `q` (`2 * √n ≤ √(alphaSq n) * q n`, `alphaSq n ≤ 1`).
* **Theorem 1.1 (p. 2), Lemma 4.3 (p. 31), and Section 3.3 (pp. 28-30):**
  `exists_hybridQPT_dgs_of_quantumAvgSearchLWE_rank`,
  `exists_hybridQPT_sivp_of_quantumAvgSearchLWE_rank`, and
  `exists_hybridQPT_gapSVP_of_quantumAvgSearchLWE_rank` (together with their fine-grid torus
  counterparts `exists_hybridQPT_sivp_of_quantumTorusLWE_rank` and
  `exists_hybridQPT_gapSVP_of_quantumTorusLWE_rank`) reduce `DGS`, `SIVP_{O(n √(log n) / α)}`, and
  `GapSVP_{16 * n / α}` to single-width `1 / poly`-success quantum search-LWE solvers over
  discretized rounded-Gaussian noise `roundedGaussian (q n) √(alphaSq n)` (`Ψ̄_α`, Eq. (8), p. 15)
  for arbitrary binary polynomial-time integer moduli `q`. General mid-circuit channels
  (`UniformChannelCircuitFamily`) compose via `channelTorusLWEAvgProb_eq_toCircuitFamily` and
  `channelAvgSearchLWEProb_eq_toCircuitFamily`, and classical `IsPPTOn` solvers embed via
  `exists_quantumTorusLWESolver_of_isPPTOn`.
* **Lemma 4.4 (p. 31) and Section 5 (p. 34, Decision-LWE-to-lattice chain; excludes the §5 PKE
  scheme / Lemma 5.4):**
  `exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_rank`,
  `exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_rank`,
  `exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_rank`,
  `exists_hybridQPT_sivp_of_goodFraction_quantumPrimeDecisionLWE_rank`,
  `quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard_rank`, and
  `quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard_rank` establish the post-quantum
  worst-case `DGS`, `SIVP`, and `GapSVP` reductions and contrapositive `QuantumPrimeDecisionLWE`
  hardness for unary polynomial-time prime moduli `q ≤ poly(n)`.
* **Accepted deviations from the prose source:**
  1. **Hybrid quantum-classical model (`IsHybridQPTOn`, not single-circuit `BQP`):** worst-case
     reductions are `noncomputable` `PMF` laws certified by `IsHybridQPTOn` (uniform strict
     oracle-PPT multi-tape Turing machine querying a stateless fresh-register `GateCode`
     measurement oracle).
  2. **Search-LWE quantum oracle model (`UniformCircuitFamily` / `UniformChannelCircuitFamily`) and
     decision distinguisher model (`UniformOracleCircuitFamily`):** fixed-width quantum circuit
     families over `{H, NOT, CNOT, Toffoli}` (and deferred mid-circuit channels) without quantum
     advice or QROM access; arbitrary stateful `IsHybridQPTOn` LWE oracles are not included.
  3. **Finite-precision torus noise and rational squared width:** Theorem 3.1 uses discrete
     fine-grid `torusGridGaussian` at depth `g n ≥ sweepGridDepth` rather than unrounded real
     `Ψ_α` (following [Regev2009] §2, p. 13), and `alphaSq : ℕ → ℚ` is binary-polytime rational
     with `alphaSq n ≤ 1` (covering `α ∈ (0, 1]`).
  4. **`DGS` threshold (`2 * √n` vs. `√(2 * n)`), smoothing-parameter specialization
     (`ε(n) = 2 ^ (-n)`), `DGS` statistical distance, and `GapSVP` route:** the `DGS` target lower
     bound uses `2 * √n / α * η_{2 ^ (-n)}(L)` (a `√2` factor above `√(2 * n) / α`). In addition,
     all six registered `DGS` endpoints (`exists_hybridQPT_dgs_of_quantumTorusLWE_rank`,
     `exists_hybridQPT_dgs_of_quantumAvgSearchLWE_rank`,
     `exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_rank`,
     `exists_hybridQPT_dgs_of_singleWidth_channelTorusLWE`,
     `exists_hybridQPT_dgs_of_singleWidth_torusLWE`, and
     `exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_advantage`) specialize Theorem 3.1's
     arbitrary negligible `ε(n)` to `ε(n) = 2 ^ (-n)` (giving a strictly larger smoothing threshold
     `η_{2 ^ (-n)}(L)` than `η_{ε(n)}(L)` for slower negligible `ε(n) = n ^ (-ω(1))` by up to
     `Θ(√(n / ω(log n)))`), while the `SIVP` headlines bypass this specialization internally (via
     `qsw_hdgs_lll` with inverse-polynomial `ε`) to achieve full `O(n √(log n) / α)` /
     `ω(n √(log n) / α)`. Moreover, the `DGS` sampler achieves caller-supplied arbitrary
     inverse-polynomial half-`L¹` statistical distance `1 / (invErr n + 1)` (with the sampler `S`
     depending on `invErr`) rather than a single algorithm with exponentially small `2 ^ (-Ω(n))` /
     negligible distance ([Regev2009] §2 p. 13, Lemma 3.2 p. 19, and Lemma 3.14 p. 28), and
     `GapSVP_{16 * n / α}` routes through fine-grid primal `BDD` (`GapSVPFromBDD` +
     `PrimalBDDFromDual`) rather than [Regev2009] Lemma 3.20 (`GapCVP'`).
  5. **Integer bases and squared rational thresholds:** lattice instances are full-rank integer
     matrices `B : Matrix (Fin n) (Fin n) ℤ` (`B.det ≠ 0`, [Regev2009] p. 24) with positive
     rational squared thresholds `dSq : ℚ` for `GapSVP` and `w : ℚ` for `DGS`.

## Main results

* `Cslib.Crypto.exists_hybridQPT_dgs_of_quantumTorusLWE_rank`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_quantumTorusLWE_rank`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumTorusLWE_rank`: rank-indexed `[Regev2009]`
  Theorem 3.1 and Section 3.3 reductions from fine-grid torus (`Ψ_α`) quantum search-LWE solvers.
* `Cslib.Crypto.exists_hybridQPT_dgs_of_quantumAvgSearchLWE_rank`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_quantumAvgSearchLWE_rank`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumAvgSearchLWE_rank`: rank-indexed `[Regev2009]`
  Theorem 1.1 and Lemma 4.3 reductions from discretized rounded-Gaussian (`Ψ̄_α`) quantum search-LWE
  solvers.
* `Cslib.Crypto.exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_rank`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_rank`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_rank`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_goodFraction_quantumPrimeDecisionLWE_rank`: rank-indexed
  constructive `[Regev2009]` Lemma 4.4 and Section 3.3 reductions from post-quantum prime
  Decision-LWE and good-secret distinguishers.
* `Cslib.Crypto.quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard_rank`,
  `Cslib.Crypto.quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard_rank`: rank-indexed
  contrapositive post-quantum `PrimeLWE.QuantumPrimeDecisionLWE` hardness headlines from
  `WorstCaseQuantumSIVPHard` (`ω(n √(log n) / α)`) and `GapSVP.WorstCaseQuantumHard`
  (`16 * n / α`).

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  author's version of May 2, 2009 (`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`, 37 pp.,
  SHA-256 `15cfcb652725246f647a07bf9e993e723daa9207270fb688d342afbf51a0a656`): §1 (Theorem 1.1 p. 2,
  post-quantum `GapSVP`/`SIVP` conjecture p. 3), §2 (pp. 13-17, Definitions 2.6-2.10, Lemmas
  2.11-2.12), Theorem 3.1 (p. 18), Lemma 3.2 (p. 19), Lemmas 3.6-3.7 (pp. 20-21), Lemma 3.14
  (pp. 24-28), §3.3 (pp. 28-30), Lemmas 4.1-4.4 (pp. 30-31), and §5 (p. 34).
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], via `SIVPFromDGS` and `QuantumLatticeHardness`.

Builds on in-repo lattice and LWE reductions by Phillipp Schoppmann (`QuantumOracleWire`,
`SIVPFromDGS`, `RegevQuantumOracleReduction`), `GapSVPHard` by Abdulrahman Diaa (via
`QuantumLatticeHardness`), and `Probability/PMF/Bind` by Josha Dekker, Devon Tuma, Kexing Ying,
and Karn Seth (adapted in part from the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.LWE.TorusGrid Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability
open Cslib.Quantum Filter ProbabilityTheory Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped ENNReal NNReal Real

/-! ### 1. Rank-Indexed Growth and Approximation-Factor Helpers -/

section RankHelpers

private theorem eventually_id_log_grow :
    ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, c * Nat.log 2 (n + 1) ≤ id n := fun c =>
  (Nat.eventually_add_mul_log_add_le 0 c 1 Nat.one_lt_two).mono fun _ h => by
    simpa only [zero_add, id_eq] using h

private theorem eventually_sqrt_alphaSq_pos {q : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hαq : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (q n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 0 < √(alphaSq n : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, hαq] with n hn hαqn
  by_contra hle
  have hzero : √(alphaSq n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
  rw [hzero, zero_mul] at hαqn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [Real.sqrt_pos.mpr hn_pos]

private theorem exists_rank_sivp_const {m p : ℕ → ℕ} {alphaSq : ℕ → ℚ} {q : ℕ → ℕ}
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hp_pt : ComputableInPolyTime p encUnary encUnary)
    (hαq : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (q n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      16 * (n : ℝ) * √(Real.log ((n * (m n + 1) * (p n + 1) + 2 : ℕ) : ℝ)) ≤
        √(alphaSq n : ℝ) * (C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) / √(alphaSq n : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_sivp_log_const id' hm_pt hp_pt
  exact ⟨C, hC_pos, (hC.and (eventually_sqrt_alphaSq_pos hαq)).mono fun _ ⟨hn, hαpos⟩ => by
    rwa [mul_div_cancel₀ _ hαpos.ne']⟩

private theorem eventually_rank_gapSVP_self {q : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hαq : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (q n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ≤ √(alphaSq n : ℝ) * (16 * (n : ℝ) / √(alphaSq n : ℝ)) :=
  (eventually_sqrt_alphaSq_pos hαq).mono fun _ hαpos => by rw [mul_div_cancel₀ _ hαpos.ne']

private theorem lift_rank_sivp_of_quantumWorstCaseSearch {q : ℕ → ℕ} [∀ n, Fact (Nat.Prime (q n))]
    {alphaSq : ℕ → ℚ}
    (hq_pt : ComputableInPolyTime q encUnary encUnary)
    (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hα : ∀ᶠ n in atTop, alphaSq n ≤ 1)
    (hαq : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (q n : ℝ))
    (hsearch : ∃ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary ∧
      ∃ F_search : UniformCircuitFamily,
        ∃ᶠ n in atTop, ∀ s : Fin n → ZMod (q n),
          1 - ((2 : ℝ) ^ (1 : ℕ))⁻¹ ≤
            (((PMF.pi fun _ : Fin (M n) =>
                discreteLWESample (q n) s (roundedGaussian (q n) √(alphaSq n : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F_search n n (q n) 0 (M n)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod (q n)) = s j)) true).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∃ᶠ n in atTop,
        ∀ (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) / √(alphaSq n : ℝ))
                (intLattice B) (intColCast B U hB)}).toReal := by
  obtain ⟨M, hM, F_search, hfreq⟩ := hsearch
  obtain ⟨C, hC_pos, hγ⟩ := exists_rank_sivp_const hM (const 2) hαq
  obtain ⟨A, hA, hev⟩ := exists_hybridQPT_sivp_of_singleWidth_quantumAvgSearchLWE
    (n := id) (q := q) (m := M) (p := fun _ => 2) (alphaSq := alphaSq)
    id' (unary_to_binary.comp' hq_pt) hM (const 2) hα_pt eventually_id_log_grow
    (Eventually.of_forall fun _ => by decide) hα hαq hγ F_search
  refine ⟨C, hC_pos, A, hA, (hfreq.and_eventually hev).mono fun n ⟨hwin, hAn⟩ => hAn ?_⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)]
  refine Cslib.Probability.PMF.le_bind_apply_on_support _ fun s _ => ?_
  rw [ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)]
  exact (show ((2 : ℕ) : ℝ)⁻¹ = 1 - ((2 : ℝ) ^ (1 : ℕ))⁻¹ by norm_num).trans_le (hwin s)

end RankHelpers

/-! ### 2. `[Regev2009]` Theorem 3.1 and Section 3.3: Fine-Grid Torus Search-LWE (`Ψ_α`) -/

section TorusSearchHeadlines

variable {q m p : ℕ → ℕ} {alphaSq : ℕ → ℚ}
  (hq_pt : ComputableInPolyTime q encUnary encNat)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hp_pt : ComputableInPolyTime p encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (hp_pos : ∀ᶠ n in atTop, 0 < p n)
  (hα : ∀ᶠ n in atTop, alphaSq n ≤ 1)
  (hαq : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (q n : ℝ))

include hq_pt hm_pt hp_pt hα_pt hp_pos hα hαq

/-- **Regev (2009) Theorem 3.1 (`DGS` from fine-grid torus search-LWE `Ψ_α`)**, rank-indexed
(`n = id`): for any binary polynomial-time integer modulus `q` (prime or composite) and rational
`alphaSq ≤ 1` with `2 * √n ≤ √(alphaSq n) * q n`, any single-width `1 / p`-success unitary
`UniformCircuitFamily` search-LWE solver on fine-grid torus samples of depth
`g n ≥ sweepGridDepth (m n) (p n) (alphaSq n)` yields a uniform `IsHybridQPTOn` `DGS` sampler
within `1 / (invErr n + 1)` half-`L¹` distance at width threshold
`2 * √n / √(alphaSq n) * η_{2 ^ (-n)}(L)`. General mid-circuit channels compose via
`channelTorusLWEAvgProb_eq_toCircuitFamily`, and classical `IsPPTOn` solvers embed via
`exists_quantumTorusLWESolver_of_isPPTOn`.

([Regev2009], May 2, 2009 author PDF, Theorem 3.1, p. 18, with §2 p. 13 finite-precision torus
representation; accepted deviations: `IsHybridQPTOn` vs. `BQP`, `2 * √n` vs. `√(2 * n)` threshold,
smoothing parameter specialized from arbitrary negligible `ε(n)` to `ε(n) = 2 ^ (-n)`—giving a
strictly larger threshold `η_{2 ^ (-n)}(L)` than `η_{ε(n)}(L)` for slower negligible
`ε(n) = n ^ (-ω(1))` by up to `Θ(√(n / ω(log n)))`, while the `SIVP` headlines bypass this
internally via `qsw_hdgs_lll` with inverse-polynomial `ε`—arbitrary inverse-polynomial
`1 / (invErr n + 1)` half-`L¹` `DGS` distance vs. exponentially small `2 ^ (-Ω(n))` / negligible
distance, fine-grid `torusGridGaussian` vs. unrounded real `Ψ_α`, rational `alphaSq ≤ 1`, integer
bases.) -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_quantumTorusLWE_rank [∀ n, NeZero (q n)] {g invErr : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (hg_ge : ∀ᶠ n in atTop, sweepGridDepth (m n) (p n) (alphaSq n) ≤ g n)
    (F : UniformCircuitFamily) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin n → ZMod (q n))).bind fun s' =>
            (PMF.pi fun _ : Fin (m n) =>
                torusGridLWESample (q n) (g n) s'
                  (torusGridGaussian (q n) (g n) √(alphaSq n : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F n n (q n) (g n) (m n)
                (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod (q n)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n : ℝ) / √(alphaSq n : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n) ≤ √(w : ℝ) →
          CloseTo (S ⟨n, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr n : ℝ) + 1))) :=
  exists_hybridQPT_dgs_of_singleWidth_quantumTorusLWE id' hq_pt hm_pt hp_pt hα_pt
    eventually_id_log_grow hp_pos hα hαq hg_pt hinvErr_pt hg_ge F

/-- **Regev (2009) Theorem 3.1 + Section 3.3 (constructive `SIVP_{O(n √(log n) / α)}` from
fine-grid torus search-LWE `Ψ_α`)**, rank-indexed (`n = id`): for any fixed polynomial-time
schedules `m, p` and quantum search-LWE solver `F`, there exist a fixed constant `C > 0` and a
single uniform `IsHybridQPTOn` algorithm solving
`SIVP_{C * n * √(log (n + 2)) / √(alphaSq n)}` with probability at least `2 / 3` on every
full-rank integer lattice `B ∈ ℤ^{n × n}`.

([Regev2009], May 2, 2009 author PDF, Theorem 3.1 p. 18, Lemma 3.17 p. 29, and Lemma 2.12 p. 17.) -/
theorem exists_hybridQPT_sivp_of_quantumTorusLWE_rank [∀ n, NeZero (q n)] {g : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ n in atTop, sweepGridDepth (m n) (p n) (alphaSq n) ≤ g n)
    (F : UniformCircuitFamily) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin n → ZMod (q n))).bind fun s' =>
            (PMF.pi fun _ : Fin (m n) =>
                torusGridLWESample (q n) (g n) s'
                  (torusGridGaussian (q n) (g n) √(alphaSq n : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F n n (q n) (g n) (m n)
                (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod (q n)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) / √(alphaSq n : ℝ))
                (intLattice B) (intColCast B U hB)}).toReal := by
  obtain ⟨C, hC_pos, hγ⟩ := exists_rank_sivp_const hm_pt hp_pt hαq
  exact ⟨C, hC_pos, exists_hybridQPT_sivp_of_singleWidth_quantumTorusLWE id' hq_pt hm_pt hp_pt
    hα_pt eventually_id_log_grow hp_pos hα hαq hg_pt hg_ge hγ F⟩

/-- **Regev (2009) Theorem 3.1 + Section 3.3 (fixed-constant `GapSVP_{16 * n / α}` from fine-grid
torus search-LWE `Ψ_α`)**, rank-indexed (`n = id`): any single-width `1 / p`-success quantum
search-LWE solver on fine-grid torus samples yields a uniform `IsHybridQPTOn` algorithm deciding
`GapSVP_{16 * n / √(alphaSq n)}` with probability at least `2 / 3` on every full-rank integer
lattice `B ∈ ℤ^{n × n}` and positive rational squared threshold `dSq`.

([Regev2009], May 2, 2009 author PDF, Theorem 3.1 p. 18 and §3.3 pp. 28-30; routed via fine-grid
primal `BDD` rather than Lemma 3.20 `GapCVP'`.) -/
theorem exists_hybridQPT_gapSVP_of_quantumTorusLWE_rank [∀ n, NeZero (q n)] {g : ℕ → ℕ}
    (hg_pt : ComputableInPolyTime g encUnary encUnary)
    (hg_ge : ∀ᶠ n in atTop, sweepGridDepth (m n) (p n) (alphaSq n) ≤ g n)
    (F : UniformCircuitFamily) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin n → ZMod (q n))).bind fun s' =>
            (PMF.pi fun _ : Fin (m n) =>
                torusGridLWESample (q n) (g n) s'
                  (torusGridGaussian (q n) (g n) √(alphaSq n : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F n n (q n) (g n) (m n)
                (List.ofFn fun i => torusGridSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod (q n)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (16 * (n : ℝ) / √(alphaSq n : ℝ))
              (intLattice B) √(dSq : ℝ) b}).toReal :=
  exists_hybridQPT_gapSVP_of_singleWidth_quantumTorusLWE id' hq_pt hm_pt hp_pt hα_pt
    eventually_id_log_grow hp_pos hα hαq hg_pt hg_ge (eventually_rank_gapSVP_self hαq) F

end TorusSearchHeadlines

/-! ### 3. `[Regev2009]` Theorem 1.1 and Lemma 4.3: Discretized Search-LWE (`Ψ̄_α`) -/

section DiscretizedSearchHeadlines

variable {q m p : ℕ → ℕ} {alphaSq : ℕ → ℚ}
  (hq_pt : ComputableInPolyTime q encUnary encNat)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hp_pt : ComputableInPolyTime p encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (hp_pos : ∀ᶠ n in atTop, 0 < p n)
  (hα : ∀ᶠ n in atTop, alphaSq n ≤ 1)
  (hαq : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (q n : ℝ))

include hq_pt hm_pt hp_pt hα_pt hp_pos hα hαq

/-- **Regev (2009) Lemma 4.3 + Theorem 3.1 (`DGS` from discretized rounded-Gaussian search-LWE
`Ψ̄_α`)**, rank-indexed (`n = id`): for any binary polynomial-time integer modulus `q` (prime or
composite) and rational `alphaSq ≤ 1` with `2 * √n ≤ √(alphaSq n) * q n`, any single-width
`1 / p`-success unitary `UniformCircuitFamily` search-LWE solver over `roundedGaussian (q n)
√(alphaSq n)` yields a uniform `IsHybridQPTOn` `DGS` sampler within `1 / (invErr n + 1)` half-`L¹`
distance at width threshold `2 * √n / √(alphaSq n) * η_{2 ^ (-n)}(L)`. General mid-circuit
channels compose via `channelAvgSearchLWEProb_eq_toCircuitFamily`, and classical `IsPPTOn` solvers
embed via `exists_quantumTorusLWESolver_of_isPPTOn`.

([Regev2009], May 2, 2009 author PDF, Eq. (8) p. 15, Theorem 3.1 p. 18, and Lemma 4.3 p. 31;
specializes Theorem 3.1's arbitrary negligible `ε(n)` to `ε(n) = 2 ^ (-n)`—strictly larger
threshold `η_{2 ^ (-n)}(L)` than `η_{ε(n)}(L)` for slower negligible `ε(n) = n ^ (-ω(1))` by up to
`Θ(√(n / ω(log n)))`, whereas the `SIVP` headlines bypass this internally via `qsw_hdgs_lll` with
inverse-polynomial `ε`—alongside the other accepted deviations listed in the module docstring.) -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevReduction)
theorem exists_hybridQPT_dgs_of_quantumAvgSearchLWE_rank [∀ n, NeZero (q n)] {invErr : ℕ → ℕ}
    (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (F : UniformCircuitFamily) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin n → ZMod (q n))).bind fun s' =>
            (PMF.pi fun _ : Fin (m n) =>
                discreteLWESample (q n) s'
                  (roundedGaussian (q n) √(alphaSq n : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F n n (q n) 0 (m n)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod (q n)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 → ∀ (w : ℚ) (hw : 0 < w),
          2 * √(n : ℝ) / √(alphaSq n : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n) ≤ √(w : ℝ) →
          CloseTo (S ⟨n, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr n : ℝ) + 1))) :=
  exists_hybridQPT_dgs_of_singleWidth_quantumAvgSearchLWE id' hq_pt hm_pt hp_pt hα_pt
    eventually_id_log_grow hp_pos hα hαq hinvErr_pt F

/-- **Regev (2009) Theorem 1.1 (`SIVP_{O(n √(log n) / α)}` branch from discretized search-LWE
`Ψ̄_α`)**, rank-indexed (`n = id`): for any binary polynomial-time integer modulus `q` (prime or
composite), rational `alphaSq ≤ 1` with `2 * √n ≤ √(alphaSq n) * q n`, and any fixed
polynomial-time schedules `m, p` and quantum search-LWE solver `F` on `roundedGaussian (q n)
√(alphaSq n)`, there exist a fixed constant `C > 0` and a single uniform `IsHybridQPTOn` algorithm
solving `SIVP_{C * n * √(log (n + 2)) / √(alphaSq n)}` with probability at least `2 / 3` on every
full-rank integer lattice `B ∈ ℤ^{n × n}`.

([Regev2009], May 2, 2009 author PDF, Theorem 1.1 p. 2, Theorem 3.1 p. 18, Lemma 3.17 p. 29, and
Lemma 4.3 p. 31.) -/
theorem exists_hybridQPT_sivp_of_quantumAvgSearchLWE_rank [∀ n, NeZero (q n)]
    (F : UniformCircuitFamily) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin n → ZMod (q n))).bind fun s' =>
            (PMF.pi fun _ : Fin (m n) =>
                discreteLWESample (q n) s'
                  (roundedGaussian (q n) √(alphaSq n : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F n n (q n) 0 (m n)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod (q n)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) / √(alphaSq n : ℝ))
                (intLattice B) (intColCast B U hB)}).toReal := by
  obtain ⟨C, hC_pos, hγ⟩ := exists_rank_sivp_const hm_pt hp_pt hαq
  exact ⟨C, hC_pos, exists_hybridQPT_sivp_of_singleWidth_quantumAvgSearchLWE id' hq_pt hm_pt hp_pt
    hα_pt eventually_id_log_grow hp_pos hα hαq hγ F⟩

/-- **Regev (2009) Theorem 1.1 (`GapSVP_{16 * n / α}` branch from discretized search-LWE `Ψ̄_α`)**,
rank-indexed (`n = id`): for any binary polynomial-time integer modulus `q` (prime or composite)
and rational `alphaSq ≤ 1` with `2 * √n ≤ √(alphaSq n) * q n`, any single-width `1 / p`-success
quantum search-LWE solver over `roundedGaussian (q n) √(alphaSq n)` yields a uniform
`IsHybridQPTOn` algorithm deciding `GapSVP_{16 * n / √(alphaSq n)}` with probability at least
`2 / 3` on every full-rank integer lattice `B ∈ ℤ^{n × n}` and positive rational squared threshold
`dSq`.

([Regev2009], May 2, 2009 author PDF, Theorem 1.1 p. 2, Theorem 3.1 p. 18, §3.3 pp. 28-30, and
Lemma 4.3 p. 31; routed via fine-grid primal `BDD` rather than Lemma 3.20 `GapCVP'`.) -/
theorem exists_hybridQPT_gapSVP_of_quantumAvgSearchLWE_rank [∀ n, NeZero (q n)]
    (F : UniformCircuitFamily) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ n in atTop,
        ((p n : ℝ)⁻¹ ≤
          (((PMF.uniformOfFintype (Fin n → ZMod (q n))).bind fun s' =>
            (PMF.pi fun _ : Fin (m n) =>
                discreteLWESample (q n) s'
                  (roundedGaussian (q n) √(alphaSq n : ℝ))).bind fun X =>
              (quantumTorusLWESolverPMF F n n (q n) 0 (m n)
                (List.ofFn fun i => lweSampleToList (X i))).map fun raw =>
                decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod (q n)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (16 * (n : ℝ) / √(alphaSq n : ℝ))
              (intLattice B) √(dSq : ℝ) b}).toReal :=
  exists_hybridQPT_gapSVP_of_singleWidth_quantumAvgSearchLWE id' hq_pt hm_pt hp_pt hα_pt
    eventually_id_log_grow hp_pos hα hαq (eventually_rank_gapSVP_self hαq) F

end DiscretizedSearchHeadlines

/-! ### 4. `[Regev2009]` Lemma 4.4 and Section 5: Post-Quantum Prime Decision-LWE -/

section DecisionLWEHeadlines

variable {m q : ℕ → ℕ} {alphaSq : ℕ → ℚ}
  (hq_pt : ComputableInPolyTime q encUnary encUnary)
  (hm_pt : ComputableInPolyTime m encUnary encUnary)
  (hα_pt : ComputableInPolyTime alphaSq encUnary encRat)
  (hα : ∀ᶠ n in atTop, alphaSq n ≤ 1)
  (hαq : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) ≤ √(alphaSq n : ℝ) * (q n : ℝ))

include hq_pt hm_pt hα_pt hα hαq

/-- **Regev (2009) Lemma 4.4 + Theorem 3.1 (`DGS` from a post-quantum prime Decision-LWE
distinguisher)**, rank-indexed (`n = id`): for unary polynomial-time prime moduli `q ≤ poly(n)` and
rational `alphaSq ≤ 1` with `2 * √n ≤ √(alphaSq n) * q n`, any native uniform quantum distinguisher
`F : UniformOracleCircuitFamily` (covering unitary `UniformCircuitFamily`, general mid-circuit
`UniformChannelCircuitFamily`, and classical strict-PPT distinguishers) with non-negligible
advantage on `roundedGaussian (q n) √(alphaSq n)` yields a uniform `IsHybridQPTOn` `DGS` sampler
within `1 / (invErr n + 1)` half-`L¹` distance at infinitely many ranks `n`.

([Regev2009], May 2, 2009 author PDF, Theorem 3.1 p. 18, Lemmas 4.1-4.4 pp. 30-31, §5 p. 34;
specializes Theorem 3.1's arbitrary negligible `ε(n)` to `ε(n) = 2 ^ (-n)`—strictly larger
threshold `η_{2 ^ (-n)}(L)` than `η_{ε(n)}(L)` for slower negligible `ε(n) = n ^ (-ω(1))` by up to
`Θ(√(n / ω(log n)))`, whereas the `SIVP` headlines bypass this internally via `qsw_hdgs_lll` with
inverse-polynomial `ε`—alongside the other accepted deviations listed in the module docstring.) -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo uses ℝ≥0∞; matches RegevQuantumDecisionLWE)
theorem exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_rank [∀ n, Fact (Nat.Prime (q n))]
    {invErr : ℕ → ℕ} (hinvErr_pt : ComputableInPolyTime invErr encUnary encUnary)
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun n => Game.advantage
      (NativeQuantum.distinguishingGame
        (PrimeLWE.realEnsemble id m q fun n => roundedGaussian (q n) √(alphaSq n : ℝ)) F n)
      (NativeQuantum.distinguishingGame (PrimeLWE.uniformEnsemble id m q) F n)) :
    ∃ S : DGSInput → PMF (List ℤ), IsHybridQPTOn DGSInput.enc (encList encIntBin) S ∧
      ∃ᶠ n in atTop,
        ∀ (B : Matrix (Fin n) (Fin n) ℤ) (_hB : B.det ≠ 0) (w : ℚ) (hw : 0 < w),
          2 * √(n : ℝ) / √(alphaSq n : ℝ) *
              smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ n) ≤ √(w : ℝ) →
          CloseTo (S ⟨n, RowTable.ofMatrix B, w⟩)
            ((discreteGaussian (intLattice B) √(w : ℝ)
                (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw)) 0).map intLatticeCoords)
            (ENNReal.ofReal (1 / ((invErr n : ℝ) + 1))) :=
  exists_hybridQPT_dgs_of_quantumPrimeDecisionLWE_advantage id' hq_pt hm_pt hα_pt
    eventually_id_log_grow hα hαq hinvErr_pt F hnonnegl

/-- **Regev (2009) Lemma 4.4 + Section 3.3 (constructive `SIVP_{O(n √(log n) / α)}` from a
post-quantum prime Decision-LWE distinguisher)**, rank-indexed (`n = id`): any fixed native uniform
quantum distinguisher `F : UniformOracleCircuitFamily` with non-negligible advantage yields a fixed
constant `C > 0` and a single uniform `IsHybridQPTOn` algorithm solving
`SIVP_{C * n * √(log (n + 2)) / √(alphaSq n)}` with probability at least `2 / 3` on every
full-rank integer lattice `B ∈ ℤ^{n × n}` at infinitely many ranks `n`.

([Regev2009], May 2, 2009 author PDF, Theorem 1.1 p. 2, Theorem 3.1 p. 18, Lemma 3.17 p. 29,
Lemmas 4.1-4.4 pp. 30-31, and §5 p. 34.) -/
theorem exists_hybridQPT_sivp_of_quantumPrimeDecisionLWE_rank [∀ n, Fact (Nat.Prime (q n))]
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun n => Game.advantage
      (NativeQuantum.distinguishingGame
        (PrimeLWE.realEnsemble id m q fun n => roundedGaussian (q n) √(alphaSq n : ℝ)) F n)
      (NativeQuantum.distinguishingGame (PrimeLWE.uniformEnsemble id m q) F n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∃ᶠ n in atTop,
        ∀ (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) / √(alphaSq n : ℝ))
                (intLattice B) (intColCast B U hB)}).toReal :=
  lift_rank_sivp_of_quantumWorstCaseSearch hq_pt hα_pt hα hαq
    (PrimeLWE.exists_quantumWorstCaseSolver_of_nonnegl_advantage id m q (fun _ => 1)
      (fun n => roundedGaussian (q n) √(alphaSq n : ℝ)) id' hm_pt hq_pt (const 1) F hnonnegl)

/-- **Regev (2009) Lemma 4.4 + Section 3.3 (fixed-constant `GapSVP_{16 * n / α}` from a
post-quantum prime Decision-LWE distinguisher)**, rank-indexed (`n = id`): any native uniform
quantum distinguisher `F : UniformOracleCircuitFamily` with non-negligible advantage yields a
uniform `IsHybridQPTOn` algorithm deciding `GapSVP_{16 * n / √(alphaSq n)}` with probability at
least `2 / 3` on every full-rank integer lattice `B ∈ ℤ^{n × n}` and positive rational squared
threshold `dSq` at infinitely many ranks `n`.

([Regev2009], May 2, 2009 author PDF, Theorem 1.1 p. 2, Theorem 3.1 p. 18, §3.3 pp. 28-30,
Lemmas 4.1-4.4 pp. 30-31, and §5 p. 34; routed via fine-grid primal `BDD`.) -/
theorem exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_rank [∀ n, Fact (Nat.Prime (q n))]
    (F : UniformOracleCircuitFamily)
    (hnonnegl : ¬ Negligible fun n => Game.advantage
      (NativeQuantum.distinguishingGame
        (PrimeLWE.realEnsemble id m q fun n => roundedGaussian (q n) √(alphaSq n : ℝ)) F n)
      (NativeQuantum.distinguishingGame (PrimeLWE.uniformEnsemble id m q) F n)) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∃ᶠ n in atTop,
        ∀ (B : Matrix (Fin n) (Fin n) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (16 * (n : ℝ) / √(alphaSq n : ℝ))
              (intLattice B) √(dSq : ℝ) b}).toReal :=
  exists_hybridQPT_gapSVP_of_quantumPrimeDecisionLWE_advantage id' hq_pt hm_pt hα_pt
    eventually_id_log_grow hα hαq (eventually_rank_gapSVP_self hαq) F hnonnegl

/-- **Regev (2009) Lemmas 4.1-4.4 + Section 3.3 (constructive `SIVP_{O(n √(log n) / α)}` from a
post-quantum good-secret distinguisher)**, rank-indexed (`n = id`): any fixed native uniform
quantum distinguisher `F : UniformOracleCircuitFamily` achieving inverse-polynomial per-secret
advantage on an inverse-polynomial fraction of secrets (`PrimeLWE.quantumGoodSecretSet`, even with
arbitrary sign cancellations across secrets) yields a fixed constant `C > 0` and a single uniform
`IsHybridQPTOn` algorithm solving `SIVP_{C * n * √(log (n + 2)) / √(alphaSq n)}` with probability
at least `2 / 3` at infinitely many ranks `n`.

([Regev2009], May 2, 2009 author PDF, Theorem 3.1 p. 18, Lemma 3.17 p. 29, and Lemmas 4.1-4.4
pp. 30-31.) -/
theorem exists_hybridQPT_sivp_of_goodFraction_quantumPrimeDecisionLWE_rank
    [∀ n, Fact (Nat.Prime (q n))] (F : UniformOracleCircuitFamily) {p_gap p_frac : ℕ → ℕ}
    (hp_gap : PolynomiallyBounded p_gap) (hp_gap_pos : ∀ n, 0 < p_gap n)
    (hp_frac : PolynomiallyBounded p_frac) (hp_frac_pos : ∀ n, 0 < p_frac n)
    (hfreq : ∃ᶠ n in atTop,
      (p_frac n : ℝ)⁻¹ ≤
        ((PrimeLWE.quantumGoodSecretSet n (m n) (q n) (roundedGaussian (q n) √(alphaSq n : ℝ))
            F n (p_gap n : ℝ)⁻¹).card : ℝ) / ((q n : ℝ) ^ n)) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∃ᶠ n in atTop,
        ∀ (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨n, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) / √(alphaSq n : ℝ))
                (intLattice B) (intColCast B U hB)}).toReal :=
  lift_rank_sivp_of_quantumWorstCaseSearch hq_pt hα_pt hα hαq
    (PrimeLWE.exists_quantumWorstCaseSolver_of_nonnegl_goodFraction id m q (fun _ => 1)
      (fun n => roundedGaussian (q n) √(alphaSq n : ℝ)) id' hm_pt hq_pt (const 1) F hp_gap
      hp_gap_pos hp_frac hp_frac_pos hfreq)

/-- **Regev (2009) post-quantum Decision-LWE hardness from worst-case quantum
`SIVP_{ω(n √(log n) / α)}`**, rank-indexed (`n = id`): for unary polynomial-time prime moduli
`q ≤ poly(n)`, unary polynomial-time sample count `m`, and binary polynomial-time rational
`alphaSq ≤ 1` with `2 * √n ≤ √(alphaSq n) * q n`, if `γ n = ω(n √(log n) / α)` (i.e.,
`∀ C : ℝ, ∀ᶠ n, C * n * √(log (n + 2)) ≤ √(alphaSq n) * γ n`, matching [Regev2009] Lemma 2.12 and
`MR07Asymptotic.SISEll2_of_worstCaseSIVPHard`), then `WorstCaseQuantumSIVPHard id γ` implies
`PrimeLWE.QuantumPrimeDecisionLWE id m q` over discretized rounded-Gaussian noise `Ψ̄_α` (hence
also classical `PrimeLWE.PrimeDecisionLWE`, unitary `UniformCircuitFamily`, and general mid-circuit
`UniformChannelCircuitFamily` indistinguishability).

([Regev2009], May 2, 2009 author PDF, Theorem 1.1 p. 2, Lemma 2.12 p. 17, Theorem 3.1 p. 18,
Lemma 3.17 p. 29, Lemma 4.4 p. 31, and §5 p. 34.) -/
theorem quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard_rank [∀ n, Fact (Nat.Prime (q n))]
    {γ : ℕ → ℝ}
    (hγ : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) * √(Real.log ((n : ℝ) + 2)) ≤ √(alphaSq n : ℝ) * γ n)
    (hSIVP : WorstCaseQuantumSIVPHard id γ) :
    PrimeLWE.QuantumPrimeDecisionLWE id m q fun n => roundedGaussian (q n) √(alphaSq n : ℝ) :=
  quantumPrimeDecisionLWE_of_worstCaseQuantumSIVPHard id' hq_pt hm_pt hα_pt eventually_id_log_grow
    hα hαq hγ hSIVP

/-- **Regev (2009) post-quantum Decision-LWE hardness from worst-case quantum `GapSVP_{O(n / α)}`**,
rank-indexed (`n = id`): for unary polynomial-time prime moduli `q ≤ poly(n)`, unary
polynomial-time sample count `m`, and binary polynomial-time rational `alphaSq ≤ 1` with
`2 * √n ≤ √(alphaSq n) * q n`, if `γ` eventually satisfies `16 * n ≤ √(alphaSq n) * γ n`, then
`GapSVP.WorstCaseQuantumHard id γ` implies `PrimeLWE.QuantumPrimeDecisionLWE id m q` over
discretized rounded-Gaussian noise `Ψ̄_α` (hence also classical `PrimeLWE.PrimeDecisionLWE`, unitary
`UniformCircuitFamily`, and general mid-circuit `UniformChannelCircuitFamily`
indistinguishability).

([Regev2009], May 2, 2009 author PDF, Theorem 1.1 p. 2, Theorem 3.1 p. 18, §3.3 pp. 28-30, Lemma 4.4
p. 31, and §5 p. 34; routed via fine-grid primal `BDD`.) -/
theorem quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard_rank [∀ n, Fact (Nat.Prime (q n))]
    {γ : ℕ → ℝ} (hγ : ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ≤ √(alphaSq n : ℝ) * γ n)
    (hGap : GapSVP.WorstCaseQuantumHard id γ) :
    PrimeLWE.QuantumPrimeDecisionLWE id m q fun n => roundedGaussian (q n) √(alphaSq n : ℝ) :=
  quantumPrimeDecisionLWE_of_gapSVP_worstCaseQuantumHard id' hq_pt hm_pt hα_pt
    eventually_id_log_grow hα hαq hγ hGap

end DecisionLWEHeadlines

end Cslib.Crypto
