/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.AMLifting
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Amplification
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.GranularMA
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.HistogramPoP
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.IsolatedElements
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.IsolatedLowerBound
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.LabelInvariant
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.MALifting
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.PublicCoin
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.ZK
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.ZKProtocols
import Mathlib.Tactic.NormNum

/-!
# Interactive proofs, proofs of proximity, and zero-knowledge for distribution testing

Umbrella module re-exporting the sample-access distribution interactive proof (IP), Merlin-Arthur
(MA), public-coin Arthur-Merlin (AM), label-invariant histogram proof-of-proximity, and
zero-knowledge-over-samplers library under `Cslib.DistributionTesting.Interactive`, and proving the
flagship cross-track exponential separation between 1-round private-coin distribution IPs and
arbitrary-round public-coin AM (and MA) distribution testers
[ChiesaGur2018, Theorems 4 and 5, p. 53:5].

## Module layout

* `Interactive.Basic`: `FarFrom`, `NearTo`, `Turn`, `RoundSpec`, `Transcript`, `HasCommBound`,
  `ProverStrategy`, `DetVerifierStrategy`, `runInteraction`, `DistView`, `DistVerifier`,
  `IsDistIP`, `IsTolerantDistIP`, `MADistVerifier`, `IsMADistTester`, `IsNPDistTester`, and
  `majorityRule`.
* `Interactive.PublicCoin`: `DistAMVerifier`, `IsAMDistIP`, `runPublicCoin`, `Cslib.Interactive`
  bridge, and communication-free sample amplification `DistAMVerifier.amplifySamples`.
* `Interactive.Amplification`: majority amplification for `IsTester` and `IsMADistTester`, and
  adaptive sequential repetition `DistVerifier.repeatSeq` via `BernoulliAzuma`.
* `Interactive.GranularMA`: Chiesa-Gur Section 5.1 generic `O(√n / ε²)`-sample,
  `O(n log(n / ε))`-proof-bit MA upper bound (`exists_maDistTester_any_property`).
* `Interactive.MALifting`: Chiesa-Gur Theorem 2 MA lifting (`ma_lifting_to_tester`), singleton
  prover elimination (`singleton_ma_to_tester`), and `Ω(√n / ε²)` MA uniformity lower bound
  (`uniform_ma_lower_bound`).
* `Interactive.AMLifting`: recursive interaction-tree value `treeValue`, `1`-Lipschitz stability,
  and Chiesa-Gur Theorem 5 `r`-round AM lifting (`am_lifting_to_tester`).
* `Interactive.IsolatedElements`: `isolatedProperty`, `conflictMass`, and the 1-round private-coin
  IP `isolatedIP` (`isolatedIP_isDistIP_one_third`, `hasCommBound_isolatedRoundSpec`).
* `Interactive.IsolatedLowerBound`: SMP equality reduction proving the `Ω(√n / log n)` proof-free
  lower bound for `isolatedProperty` (`bpp_lower_bound_isolatedProperty`,
  `sqrt_div_log_le_of_isTester_isolatedProperty`).
* `Interactive.LabelInvariant`: `IsLabelInvariant`, `flattenByPartition`, `ApproxHistogram`, and
  permutation coupling (`exists_perm_dist_le_of_same_approxHistogram`).
* `Interactive.HistogramPoP`: `supportSizeMAVerifier`, `flatUniformMAVerifier`, the 2-message
  `unseenBatch_hoeffding_bound` engine, `heavyCoreVerifier`, and `tolerantClosenessMAVerifier`.
* `Interactive.ZK`: `SampleSimulator`, `MaliciousDistVerifier`, `IsDistIPWith`,
  `IsStatisticalHVZK`, `IsPerfectHVZK`, `IsStatisticalMaliciousZK`, `IsPerfectMaliciousZK`,
  composition, `SampleBasedProver.isPerfectMaliciousZK`, and Le Cam simulator lower bounds.
* `Interactive.ZKProtocols`: `isolatedIP_isPerfectHVZK`, unconditional Perfect HVZK vs.
  Malicious-Verifier Statistical ZK separation (`isolatedIP_hvzk_not_maliciousZK`), non-singleton
  sample-based `heavyAtomIP_two_thirds_and_maliciousZK`, and statistical-vs-perfect HVZK separation
  (`rareLeakVerifier_isStatisticalHVZK`, `rareLeakVerifier_not_perfectHVZK`).

## Main results

* `Cslib.DistributionTesting.Interactive.am_lower_bound_isolatedProperty`,
  `Cslib.DistributionTesting.Interactive.sqrt_div_log_le_of_isAMDistIP_isolatedProperty`:
  `(c + 3) * s = Ω(√n / log n)` lower bound for every `r`-round public-coin AM tester of
  `isolatedProperty n` at `ε ≤ 1 / 20`, combining `am_lifting_to_tester` and
  `bpp_lower_bound_isolatedProperty`.
* `Cslib.DistributionTesting.Interactive.ma_lower_bound_isolatedProperty`,
  `Cslib.DistributionTesting.Interactive.sqrt_div_log_le_of_isMADistTester_isolatedProperty`:
  `(p + 2) * s = Ω(√n / log n)` lower bound for every MA tester of `isolatedProperty n` at
  `ε ≤ 1 / 20`.
* `Cslib.DistributionTesting.Interactive.exponential_separation_ip_vs_am`: flagship cross-track
  Chiesa-Gur Theorems 4 + 5 separation combined with `isolatedIP_isPerfectHVZK`: for
  `isolatedProperty n`, `isolatedIP` is a 1-round private-coin, Perfect HVZK distribution IP with
  `⌈3 / ε⌉₊ = O(1 / ε)` samples and `O((1 / ε) log (n + 1))` communication bits, whereas every
  `r`-round public-coin AM tester and every MA tester requires `(c + 3) * s = Ω(√n / log n)`
  (respectively `(p + 2) * s = Ω(√n / log n)`).

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14, Theorems 1, 2, 4, and 5][ChiesaGur2018].
* [I. Berman, R. D. Rothblum, V. Vaikuntanathan, *Zero-Knowledge Proofs of Proximity*, ITCS 2018,
  LIPIcs Vol. 94, Art. 19, pp. 19:1-19:20][BermanRothblumVaikuntanathan2018].
* [T. Herman, G. N. Rothblum, *Verifying the Unseen: Interactive Proofs for Label-Invariant
  Distribution Properties*, STOC 2022, pp. 1208-1219][HermanRothblum2022].
* [T. Herman, G. N. Rothblum, *How to Verify Any (Reasonable) Distribution Property:
  Computationally Sound Argument Systems for Distributions*, arXiv:2409.06594][HermanRothblum2024].
-/

public section

namespace Cslib.DistributionTesting.Interactive

/-! ### Public-coin AM and MA lower bounds for `isolatedProperty` -/

/-- **Chiesa-Gur AM lower bound for `isolatedProperty` (squared form)**
[ChiesaGur2018, Theorems 4 and 5, p. 53:5]: every `r`-round public-coin AM distribution tester for
`isolatedProperty n` at proximity `ε ≤ 1 / 20` with communication bound `c` bits and `s` samples
satisfies `n ≤ 257 * (18 * (c + 3) * s * Nat.clog 2 n + 1) ^ 2`. -/
theorem am_lower_bound_isolatedProperty {n c : ℕ} {s : RoundSpec}
    {V : DistAMVerifier (Fin n) s} {ε : ℝ}
    (hcomm : HasCommBound s c)
    (hV : IsAMDistIP V (isolatedProperty n) ε (2 / 3) (1 / 3))
    (hε : ε ≤ 1 / 20) :
    (n : ℝ) ≤ 257 * ((18 * (c + 3) * V.samples * Nat.clog 2 n + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨T, hT⟩ := am_lifting_to_tester hcomm hV
  exact bpp_lower_bound_isolatedProperty hT hε

/-- **Chiesa-Gur AM lower bound for `isolatedProperty` (`Ω(√n / log n)` form)**
[ChiesaGur2018, Theorems 4 and 5, p. 53:5]: for every `n ≥ 2` and `ε ≤ 1 / 20`, any `r`-round
public-coin AM distribution tester for `isolatedProperty n` with communication bound `c` bits and
`s` samples satisfies `(√n / 17 - 1) / Nat.clog 2 n ≤ 18 * (c + 3) * s`. -/
theorem sqrt_div_log_le_of_isAMDistIP_isolatedProperty {n c : ℕ} {s : RoundSpec}
    {V : DistAMVerifier (Fin n) s} {ε : ℝ}
    (hcomm : HasCommBound s c)
    (hV : IsAMDistIP V (isolatedProperty n) ε (2 / 3) (1 / 3))
    (hε : ε ≤ 1 / 20) (hn : 2 ≤ n) :
    (Real.sqrt (n : ℝ) / 17 - 1) / (Nat.clog 2 n : ℝ) ≤
      18 * ((c : ℝ) + 3) * (V.samples : ℝ) := by
  obtain ⟨T, hT⟩ := am_lifting_to_tester hcomm hV
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
    sqrt_div_log_le_of_isTester_isolatedProperty hT hε hn

/-- **Chiesa-Gur MA lower bound for `isolatedProperty` (squared form)**
[ChiesaGur2018, Theorems 2(1) and 4, pp. 53:4-53:5]: every MA distribution tester for
`isolatedProperty n` at proximity `ε ≤ 1 / 20` with proof length `p` bits and `s` samples satisfies
`n ≤ 257 * (18 * (p + 2) * s * Nat.clog 2 n + 1) ^ 2`. -/
theorem ma_lower_bound_isolatedProperty {n p : ℕ} {Proof : Type}
    {M : MADistVerifier (Fin n) Proof} {ε : ℝ}
    (hcomm : HasCommBound [.prover Proof] p)
    (hM : IsMADistTester M (isolatedProperty n) ε (2 / 3) (1 / 3))
    (hε : ε ≤ 1 / 20) :
    (n : ℝ) ≤ 257 * ((18 * (p + 2) * M.samples * Nat.clog 2 n + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨T, hT⟩ := ma_lifting_to_tester hcomm hM
  exact bpp_lower_bound_isolatedProperty hT hε

/-- **Chiesa-Gur MA lower bound for `isolatedProperty` (`Ω(√n / log n)` form)**
[ChiesaGur2018, Theorems 2(1) and 4, pp. 53:4-53:5]: for every `n ≥ 2` and `ε ≤ 1 / 20`, any MA
distribution tester for `isolatedProperty n` with proof length `p` bits and `s` samples satisfies
`(√n / 17 - 1) / Nat.clog 2 n ≤ 18 * (p + 2) * s`. -/
theorem sqrt_div_log_le_of_isMADistTester_isolatedProperty {n p : ℕ} {Proof : Type}
    {M : MADistVerifier (Fin n) Proof} {ε : ℝ}
    (hcomm : HasCommBound [.prover Proof] p)
    (hM : IsMADistTester M (isolatedProperty n) ε (2 / 3) (1 / 3))
    (hε : ε ≤ 1 / 20) (hn : 2 ≤ n) :
    (Real.sqrt (n : ℝ) / 17 - 1) / (Nat.clog 2 n : ℝ) ≤
      18 * ((p : ℝ) + 2) * (M.samples : ℝ) := by
  obtain ⟨T, hT⟩ := ma_lifting_to_tester hcomm hM
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
    sqrt_div_log_le_of_isTester_isolatedProperty hT hε hn

/-! ### Flagship cross-track exponential separation: IP vs. AM (and MA) -/

/-- **Exponential separation between private-coin IP and public-coin AM (and MA) distribution
testers** [ChiesaGur2018, Theorems 4 and 5, p. 53:5]: for every domain size `n ≥ 2` and proximity
`0 < ε ≤ 1 / 20`, letting `k = ⌈3 / ε⌉₊`:

1. `isolatedIP n k` is a 1-round (`roundCount = 1`) private-coin distribution IP for
   `isolatedProperty n` with `k = O(1 / ε)` samples, at most `k * (Nat.clog 2 (n + 1) + 1) =
   O((1 / ε) log (n + 1))` communication bits, perfect completeness `1`, adaptive soundness `1 / 3`,
   and Perfect HVZK with simulator budget `qSim = k` (zero extra samples).
2. Every `r`-round public-coin AM distribution tester for `isolatedProperty n` at proximity `ε`
   with communication bound `c` bits and `s` samples satisfies
   `(√n / 17 - 1) / Nat.clog 2 n ≤ 18 * (c + 3) * s`.
3. Every MA distribution tester for `isolatedProperty n` at proximity `ε` with proof bound `p` bits
   and `s` samples satisfies
   `(√n / 17 - 1) / Nat.clog 2 n ≤ 18 * (p + 2) * s`.

For `c ≥ 1` or `p ≥ 1`, respectively, the additive constants can be absorbed into the bit bounds.
At zero bits, a proof-free tester can use an empty AM transcript or a single MA proof of type
`Unit`, so the unshifted products vanish regardless of sample complexity. -/
theorem exponential_separation_ip_vs_am {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) :
    let k : ℕ := ⌈3 / ε⌉₊
    roundCount (isolatedRoundSpec n k) = 1 ∧
      (isolatedIP n k).samples = k ∧
      HasCommBound (isolatedRoundSpec n k) (k * (Nat.clog 2 (n + 1) + 1)) ∧
      IsDistIPWith (isolatedIP n k) (fun p => isolatedHonestProver p k)
        (isolatedProperty n) ε 1 (1 / 3) ∧
      IsPerfectHVZK (isolatedIP n k) (fun p => isolatedHonestProver p k)
        (isolatedProperty n) k ∧
      (∀ (rSpec : RoundSpec) (V : DistAMVerifier (Fin n) rSpec) (c : ℕ),
        HasCommBound rSpec c →
        IsAMDistIP V (isolatedProperty n) ε (2 / 3) (1 / 3) →
        (Real.sqrt (n : ℝ) / 17 - 1) / (Nat.clog 2 n : ℝ) ≤
          18 * ((c : ℝ) + 3) * (V.samples : ℝ)) ∧
      (∀ (Proof : Type) (M : MADistVerifier (Fin n) Proof) (p : ℕ),
        HasCommBound [.prover Proof] p →
        IsMADistTester M (isolatedProperty n) ε (2 / 3) (1 / 3) →
        (Real.sqrt (n : ℝ) / 17 - 1) / (Nat.clog 2 n : ℝ) ≤
          18 * ((p : ℝ) + 2) * (M.samples : ℝ)) := by
  intro k
  obtain ⟨hIP, hHVZK⟩ := isolatedIP_isDistIP_and_isPerfectHVZK n hε0
  exact ⟨by simp [isolatedRoundSpec], rfl, hasCommBound_isolatedRoundSpec n k, hIP, hHVZK,
    fun _ _ _ hcomm hV => sqrt_div_log_le_of_isAMDistIP_isolatedProperty hcomm hV hε1 hn,
    fun _ _ _ hcomm hM => sqrt_div_log_le_of_isMADistTester_isolatedProperty hcomm hM hε1 hn⟩

/-! ### Concrete evaluation witness -/

/-- Non-vacuous concrete evaluation of `exponential_separation_ip_vs_am` at `n = 10000`,
`ε = 1 / 20`: `isolatedIP 10000 60` is a 1-round, 60-sample, `≤ 900`-bit Perfect HVZK distribution
IP, while every public-coin AM verifier for `isolatedProperty 10000` at `ε = 1 / 20` requires
`1 ≤ V.samples` (since `(100 / 17 - 1) / 14 > 0` forces `18 * (c + 3) * V.samples > 0`). -/
private example :
    HasCommBound (isolatedRoundSpec 10000 60) 900 ∧
      IsDistIPWith (isolatedIP 10000 60) (fun p => isolatedHonestProver p 60)
        (isolatedProperty 10000) (1 / 20) 1 (1 / 3) ∧
      IsPerfectHVZK (isolatedIP 10000 60) (fun p => isolatedHonestProver p 60)
        (isolatedProperty 10000) 60 ∧
      (∀ (rSpec : RoundSpec) (V : DistAMVerifier (Fin 10000) rSpec) (c : ℕ),
        HasCommBound rSpec c →
        IsAMDistIP V (isolatedProperty 10000) (1 / 20) (2 / 3) (1 / 3) →
        1 ≤ V.samples) := by
  obtain ⟨-, -, hcomm, hIP, hHVZK, hAM, -⟩ :=
    exponential_separation_ip_vs_am (n := 10000) (by decide) (ε := 1 / 20) (by norm_num) le_rfl
  have hk : ⌈(3 : ℝ) / (1 / 20 : ℝ)⌉₊ = 60 := by norm_num
  have hlog1 : Nat.clog 2 10001 = 14 := by decide
  have hlog0 : Nat.clog 2 10000 = 14 := by decide
  have hsqrt : Real.sqrt ((10000 : ℕ) : ℝ) = 100 := by
    rw [show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hk] at hcomm hIP hHVZK
  refine ⟨by simpa only [hlog1] using hcomm, hIP, hHVZK, fun rSpec V c hc hV => ?_⟩
  have hlb := hAM rSpec V c hc hV
  rw [hsqrt, hlog0] at hlb
  by_contra hlt
  have h0 : V.samples = 0 := by omega
  rw [h0] at hlb
  norm_num at hlb

end Cslib.DistributionTesting.Interactive
