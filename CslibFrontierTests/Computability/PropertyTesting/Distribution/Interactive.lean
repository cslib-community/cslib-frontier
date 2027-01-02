/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive
import Mathlib.Tactic.NormNum

/-!
# Cross-module integration and boundary witnesses for distribution interactive proofs

External `module` client importing only the barrel
`CslibFrontier.Computability.PropertyTesting.Distribution.Interactive` to exercise cross-track
interactions and negative/boundary sharpness:

1. End-to-end Chiesa-Gur IP-vs-AM/MA exponential separation coupled with Perfect HVZK and
   malicious-ZK impossibility on `Fin 1000000` at `ε = 1 / 20`.
2. Two-sided `Θ(√n / ε²)` MA uniformity complexity match combining `GranularMA` and `MALifting`,
   plus the `n = 1` domain-size sharpness witness for `uniform_ma_lower_bound`.
3. Label-dependence witness `¬ IsLabelInvariant (isolatedProperty 4)` and `Fin 2` boundary
   characterization of `isolatedProperty 2` explaining `3 ≤ n` in `isolatedIP_not_maliciousZK`.
4. Sequential HVZK composition (`DistVerifier.seqCompose`) alongside the statistical-vs-perfect
   HVZK separation (`rareLeakVerifier`).
5. Label-invariant histogram invariance coupled with support-size MA and tolerant unseen-batch
   verification on `Fin 4`.
-/

namespace CslibFrontierTests.Computability.PropertyTesting.Distribution.Interactive

open Cslib.DistributionTesting.Interactive Cslib.Probability.PMF
open scoped ENNReal

-- Both unshifted products can vanish for every n. Lift a generic MA tester to a proof-free
-- tester, then run it with a singleton MA proof or an empty AM transcript.
example (n : ℕ) :
    (HasCommBound [.prover Unit] 0 ∧ ∃ M : MADistVerifier (Fin n) Unit,
      IsMADistTester M (isolatedProperty n) (1 / 20) (2 / 3) (1 / 3)) ∧
    (HasCommBound [] 0 ∧ ∃ V : DistAMVerifier (Fin n) [],
      IsAMDistIP V (isolatedProperty n) (1 / 20) (2 / 3) (1 / 3)) := by
  obtain ⟨Proof, M, c, hc, hM, -, -⟩ :=
    exists_maDistTester_any_property (isolatedProperty n) (ε := 1 / 20) (by norm_num)
  obtain ⟨T, hT⟩ := ma_lifting_to_tester hc hM
  have hzero : HasCommBound [.prover Unit] 0 := by
    simpa only [add_zero] using hasCommBound_nil.cons (t := .prover Unit) inferInstance (by simp)
  let k := 18 * (c + 2) * M.samples
  let V : DistAMVerifier (Fin n) [] := ⟨k, (), fun _ => T⟩
  have hacc (p : PMF (Fin n)) (π : ProverStrategy []) :
      V.acceptProb p π = Cslib.DistributionTesting.acceptProb T p := by
    rw [DistAMVerifier.acceptProb_eq_bind, runPublicCoin_nil, PMF.pure_bind,
      Cslib.DistributionTesting.acceptProb_eq]
  refine ⟨⟨hzero, ⟨k, fun _ => T⟩, ?_⟩, hasCommBound_nil, V, ?_⟩
  · refine ⟨fun p hp => ⟨(), ?_⟩, fun p hp _ => ?_⟩
    · rw [MADistVerifier.acceptProb_eq]
      exact hT.accept p hp
    · rw [MADistVerifier.acceptProb_eq]
      exact hT.reject p hp
  · refine ⟨fun p hp => ⟨(), ?_⟩, fun p hp π => ?_⟩
    · rw [hacc]
      exact hT.accept p hp
    · rw [hacc]
      exact hT.reject p hp

-- 1. Cross-track IP vs. AM/MA separation + Perfect HVZK + Malicious-ZK impossibility on
-- `Fin 1000000` at `ε = 1 / 20`: `isolatedIP` uses 60 samples and `<= 1260` bits (1 round,
-- Perfect HVZK, NOT malicious-verifier statistical ZK for any budget `qSim`), while positive LHS
-- `(1000 / 17 - 1) / 20 > 0` forces `1 <= V.samples` for every AM tester and `1 <= M.samples`
-- for every MA tester.
example (qSim : ℕ → ℕ) :
    roundCount (isolatedRoundSpec 1000000 60) = 1 ∧
      HasCommBound (isolatedRoundSpec 1000000 60) 1260 ∧
      IsDistIPWith (isolatedIP 1000000 60) (fun p => isolatedHonestProver p 60)
        (isolatedProperty 1000000) (1 / 20) 1 (1 / 3) ∧
      IsPerfectHVZK (isolatedIP 1000000 60) (fun p => isolatedHonestProver p 60)
        (isolatedProperty 1000000) 60 ∧
      ¬ IsStatisticalMaliciousZK (fun p => isolatedHonestProver p 60)
        (isolatedProperty 1000000) Unit Bool qSim ((1 / 4 : NNReal) : ℝ≥0∞) ∧
      (∀ (rSpec : RoundSpec) (V : DistAMVerifier (Fin 1000000) rSpec) (c : ℕ),
        HasCommBound rSpec c →
        IsAMDistIP V (isolatedProperty 1000000) (1 / 20) (2 / 3) (1 / 3) →
        1 ≤ V.samples) ∧
      (∀ (Proof : Type) (M : MADistVerifier (Fin 1000000) Proof) (p : ℕ),
        HasCommBound [.prover Proof] p →
        IsMADistTester M (isolatedProperty 1000000) (1 / 20) (2 / 3) (1 / 3) →
        1 ≤ M.samples) := by
  obtain ⟨hr, -, hcomm, hIP, hHVZK, hAM, hMA⟩ :=
    exponential_separation_ip_vs_am (n := 1000000) (by decide) (ε := 1 / 20) (by norm_num) le_rfl
  have hk : ⌈(3 : ℝ) / (1 / 20 : ℝ)⌉₊ = 60 := by norm_num
  have hlog1 : Nat.clog 2 1000001 = 20 := by decide
  have hlog0 : Nat.clog 2 1000000 = 20 := by decide
  have hsqrt : Real.sqrt ((1000000 : ℕ) : ℝ) = 1000 := by
    rw [show ((1000000 : ℕ) : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hk] at hr hcomm hIP hHVZK
  refine ⟨hr, by simpa only [hlog1] using hcomm, hIP, hHVZK,
    (isolatedIP_hvzk_not_maliciousZK (n := 1000000) (k := 60) (by decide) (by decide) qSim
      (δ := (1 / 4 : NNReal)) (by norm_num)).2,
    fun rSpec V c hc hV => ?_, fun Proof M p hp hM => ?_⟩
  · have hlb := hAM rSpec V c hc hV
    rw [hsqrt, hlog0] at hlb
    by_contra hlt
    have h0 : V.samples = 0 := by omega
    rw [h0] at hlb
    norm_num at hlb
  · have hlb := hMA Proof M p hp hM
    rw [hsqrt, hlog0] at hlb
    by_contra hlt
    have h0 : M.samples = 0 := by omega
    rw [h0] at hlb
    norm_num at hlb

-- 2. Two-sided `Θ(√n / ε²)` MA uniformity complexity match combining `GranularMA` and
-- `MALifting`: on every domain `α` of size `n >= 2` and `0 < ε <= 1 / 2`, there exists an MA
-- uniformity tester whose sample complexity is simultaneously bounded above by `69168 * √n / ε²`
-- and bounded below by `n <= 810 * s^2 * ε^4`.
example {α : Type} [Fintype α] [Nonempty α] (h2 : 2 ≤ Fintype.card α)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (Proof : Type) (M : MADistVerifier α Proof) (c : ℕ),
      HasCommBound [.prover Proof] c ∧
      IsMADistTester M {uniformOfFintype α} ε (2 / 3) (1 / 3) ∧
      (M.samples : ℝ) ≤ 69168 * Real.sqrt (Fintype.card α) / ε ^ 2 ∧
      (Fintype.card α : ℝ) ≤ 810 * (M.samples : ℝ) ^ 2 * ε ^ 4 := by
  obtain ⟨Proof, M, c, hcomm, hM, hub, -⟩ :=
    exists_maDistTester_any_property (α := α) {uniformOfFintype α} hε0
  exact ⟨Proof, M, c, hcomm, hM, hub, uniform_ma_lower_bound h2 hM hε1⟩

-- 3. Sharpness of `2 <= Fintype.card α` in `uniform_ma_lower_bound`: on `Fin 1`, a 0-sample
-- constant-`true` MA verifier tests uniformity at `ε = 1 / 2` (so `1 <= 810 * 0^2 * (1/2)^4`
-- fails).
example :
    ∃ M : MADistVerifier (Fin 1) Unit,
      M.samples = 0 ∧
      IsMADistTester M {uniformOfFintype (Fin 1)} (1 / 2) (2 / 3) (1 / 3) := by
  refine ⟨⟨0, fun _ _ => PMF.pure true⟩, rfl, fun _ _ => ⟨(), ?_⟩, fun p hfar _ => ?_⟩
  · rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
    simp
    norm_num
  · have heq : p = uniformOfFintype (Fin 1) := by
      ext x
      rw [Subsingleton.elim x 0]
      have hp1 : p 0 = 1 := by simpa [tsum_fintype] using p.tsum_coe
      have hu1 : uniformOfFintype (Fin 1) 0 = 1 := by simp [uniformOfFintype_apply]
      exact hp1.trans hu1.symm
    have hdist := hfar (uniformOfFintype (Fin 1)) rfl
    rw [heq, dist_self] at hdist
    norm_num at hdist

-- 4. Negative cross-track boundary witness: `isolatedProperty 4` is NOT label-invariant (unlike
-- uniformity, `supportSizeLe`, and `flatUniformProperty`), and on `Fin 2` every isolated
-- distribution is a point mass (explaining why `isolatedIP_not_maliciousZK` requires `3 <= n`).
example :
    ¬ IsLabelInvariant (isolatedProperty 4) ∧
      IsLabelInvariant ({uniformOfFintype (Fin 4)} : Set (PMF (Fin 4))) ∧
      IsLabelInvariant (supportSizeLe (Fin 4) 2) ∧
      IsLabelInvariant (flatUniformProperty (Fin 4) 2) ∧
      (∀ p ∈ isolatedProperty 2, p = PMF.pure 0 ∨ p = PMF.pure 1) := by
  refine ⟨fun hinv => ?_, isLabelInvariant_uniform, isLabelInvariant_supportSizeLe _ _,
    isLabelInvariant_flatUniformProperty _ _, fun p hp => ?_⟩
  · let p02 : PMF (Fin 4) := PMF.ofFintype
      (fun i : Fin 4 => if i.val = 0 ∨ i.val = 2 then (2 : ℝ≥0∞)⁻¹ else 0) (by
        rw [Fin.sum_univ_four]
        simp [ENNReal.inv_two_add_inv_two])
    have hp02 : p02 ∈ isolatedProperty 4 := by
      intro i hi
      fin_cases i <;> simp [p02] at hi ⊢
    have hmap := hinv p02 hp02 (Equiv.swap (1 : Fin 4) 2) 0 (by decide)
    have h0 : (p02.map (Equiv.swap (1 : Fin 4) 2)) 0 ≠ 0 := by
      rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
      exact ⟨0, by simp [p02], by decide⟩
    have h1 : (p02.map (Equiv.swap (1 : Fin 4) 2)) 1 ≠ 0 := by
      rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
      exact ⟨2, by simp [p02], Equiv.swap_apply_right 1 2⟩
    rcases hmap with hzero | hzero
    · exact h0 hzero
    · exact h1 hzero
  · rcases hp 0 (by decide) with h0 | h1
    · right
      ext i
      fin_cases i
      · simp [h0]
      · have hsum : p 0 + p 1 = 1 := by simpa [tsum_fintype, Fin.sum_univ_two] using p.tsum_coe
        simp [h0] at hsum
        simp [hsum]
    · have h1' : p 1 = 0 := h1
      left
      ext i
      fin_cases i
      · have hsum : p 0 + p 1 = 1 := by simpa [tsum_fintype, Fin.sum_univ_two] using p.tsum_coe
        simp [h1'] at hsum
        simp [hsum]
      · simp [h1']

-- 5. Sequential HVZK composition (`DistVerifier.seqCompose` + `IsPerfectHVZK.seqCompose`) and
-- statistical-vs-perfect HVZK separation (`rareLeakVerifier` + `IsStatisticalHVZK.mono_property`).
example :
    IsPerfectHVZK ((isolatedIP 4 2).seqCompose (isolatedIP 4 2) Bool.and)
      (fun p => ProverStrategy.append (isolatedRoundSpec 4 2) (isolatedRoundSpec 4 2)
        (isolatedHonestProver p 2) (isolatedHonestProver p 2))
      (isolatedProperty 4) 4 ∧
      IsDistIPWith (rareLeakVerifier 4 10) (rareLeakHonestProver 10)
        (lowTrueProperty (1 / 4)) (1 / 2) (2 / 3) (1 / 3) ∧
      IsStatisticalHVZK (rareLeakVerifier 4 10) (rareLeakHonestProver 10)
        (lowTrueProperty (1 / 4)) 8 ((2 : ℝ≥0∞)⁻¹ ^ 10) ∧
      ∀ qSim : ℕ, ¬ IsPerfectHVZK (rareLeakVerifier 4 10) (rareLeakHonestProver 10)
        (lowTrueProperty (1 / 4)) qSim := by
  refine ⟨?_, ?_, ?_, fun qSim => rareLeakVerifier_not_perfectHVZK 4 10 qSim⟩
  · simpa only [show 2 + 2 = 4 by decide] using
      (isolatedIP_isPerfectHVZK 4 2).seqCompose (isolatedIP_isPerfectHVZK 4 2) Bool.and
  · exact (rareLeakVerifier_isDistIPWith 4 10).mono le_rfl (by norm_num) (by norm_num)
  · exact (rareLeakVerifier_isStatisticalHVZK 4 10).mono_property (Set.subset_univ _)

-- 6. Cross-track label-invariant histogram and distribution PoP integration on `Fin 4`:
-- relabeling preserves `approxHistogram` and `supportSizeLe`, while `exists_supportSizeMAVerifier`
-- and `exists_heavyCoreVerifier_two_thirds` instantiate simultaneously via the barrel.
example :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    approxHistogram ((PMF.pure (0 : Fin 4)).map σ) (1 / 2) =
        approxHistogram (PMF.pure (0 : Fin 4)) (1 / 2) ∧
      (PMF.pure (0 : Fin 4)).map σ ∈ supportSizeLe (Fin 4) 1 ∧
      IsMADistTester (supportSizeMAVerifier (Fin 4) 1 ⌈2 / (1 / 2 : ℝ)⌉₊)
        (supportSizeLe (Fin 4) 1) (1 / 2) 1 (1 / 3) ∧
      IsTolerantDistIP
        (heavyCoreVerifier (Fin 4) 1 2 ⌈2 * Real.log 6 / ((3 / 4 : ℝ) - 1 / 4) ^ 2⌉₊
          (1 / 4) (3 / 4))
        (supportSizeLe (Fin 4) 1) (1 / 4) (3 / 4) (2 / 3) (1 / 3) := by
  intro σ
  refine ⟨approxHistogram_map_perm _ σ _,
    isLabelInvariant_supportSizeLe (Fin 4) 1 _ (by simp [supportSizeLe]) σ,
    (exists_supportSizeMAVerifier (α := Fin 4) 1 (ε := 1 / 2) (by norm_num)).2.2,
    (exists_heavyCoreVerifier_two_thirds (α := Fin 4) 1 2 (ε₁ := 1 / 4) (ε₂ := 3 / 4)
      (by norm_num)).2.2⟩

end CslibFrontierTests.Computability.PropertyTesting.Distribution.Interactive
