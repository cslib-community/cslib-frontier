/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Adaptive limited-supply secretary auction (`Auction 3`) tests and witnesses

Checked public-surface witnesses for `Cslib.GameTheory.OnlineMechanism.SecretaryAuction`:

* **Example 16.20** ([Parkes2007], p. 426): `naiveSecretary_not_isDSIC` (`⌊6 / e⌋ = 2`).
* **Example 16.22** ([Parkes2007], p. 427): 6-agent `Auction 3` (`k = 2`) check showing that
  a late-departure misreport `(1, 2, 6) ↦ (1, 7, 6)` cannot profit agent `0`, truthful utility is
  nonnegative, and payments match online critical values.
* **Theorem 16.21 & Theorem 16.23 / Binomial non-vacuity**: concrete checked instantiations of
  `secretaryMechanism_isDSICNoEarlyArrival`, `expectedWelfare_floor_ge`, `expectedRevenue_floor_ge`,
  `binomialExpectedWelfare_ge`, and `binomialExpectedRevenue_ge`.
-/

namespace CslibFrontierTests.GameTheory.OnlineSecretaryAuction

open Cslib.GameTheory.OnlineMechanism

/-- Concrete 6-agent Example 16.20 / 16.22 profile. -/
private def ex1622Profile : Fin 6 → AgentType (Fin 10) :=
  ![⟨1, 7, 6, by decide, by norm_num⟩,
    ⟨3, 7, 2, by decide, by norm_num⟩,
    ⟨4, 8, 4, by decide, by norm_num⟩,
    ⟨6, 7, 8, by decide, by norm_num⟩,
    ⟨8, 9, 1, by decide, by norm_num⟩,
    ⟨9, 9, 1, by decide, by norm_num⟩]

/-- Modified Example 16.22 profile where agent `0` departs early at `t = 2`. -/
private def ex1622EarlyDepProfile : Fin 6 → AgentType (Fin 10) :=
  Function.update ex1622Profile 0 ⟨1, 2, 6, by decide, by norm_num⟩

/-- Example 16.20 and Theorem 16.21 public-surface non-vacuity checks. -/
public theorem auction3_example1620_and_truthfulness :
    ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 ∧
    ¬ (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).IsDSIC ∧
    (secretaryMechanism (ι := Fin 6) (T := 10) 2).IsDSICNoEarlyArrival ∧
    (secretaryPolicy (ι := Fin 6) (T := 10) 2).IsCausal ∧
    (secretaryPolicy (ι := Fin 6) (T := 10) 2).IsMonotone :=
  ⟨naiveSecretary_not_isDSIC.1, naiveSecretary_not_isDSIC.2,
    secretaryMechanism_isDSICNoEarlyArrival 2,
    secretaryPolicy_isCausal 2,
    secretaryPolicy_isMonotone 2⟩

/-- Non-vacuous `N = 3` instantiation of Theorem 16.23 (`expectedWelfare_floor_ge` and
`expectedRevenue_floor_ge`) and `N = 2` instantiation of the `4`- and `8`-competitive
`Binomial(N, 1/2)` bounds (`binomialExpectedWelfare_ge`, `binomialExpectedRevenue_ge`). -/
example :
    let a3 : Fin 3 → Fin 3 := id
    let d3 : Fin 3 → Fin 3 := fun _ => 2
    let v3 : Fin 3 → ℝ := ![1, 4, 10]
    let had3 : ∀ i : Fin 3, a3 i ≤ d3 i := fun i => Fin.le_last i
    let hv3 : ∀ j : Fin 3, 0 ≤ v3 j := fun j => by fin_cases j <;> simp [v3]
    (Real.exp (-1) - 1 / 3) * 10 ≤
      expectedWelfare (auction3Cutoff 3) a3 d3 had3 v3 hv3 ∧
    (((auction3Cutoff 3 * (auction3Cutoff 3 - 1) : ℕ) : ℝ) / (3 * 2)) * 4 ≤
      expectedRevenue (auction3Cutoff 3) a3 d3 had3 v3 hv3 ∧
    let a2 : Fin 2 → Fin 2 := id
    let d2 : Fin 2 → Fin 2 := id
    let v2 : Fin 2 → ℝ := ![3, 8]
    let had2 : ∀ i : Fin 2, a2 i ≤ d2 i := fun _ => le_rfl
    let hv2 : ∀ j : Fin 2, 0 ≤ v2 j := fun j => by fin_cases j <;> simp [v2]
    (1 / 4 : ℝ) * 8 ≤ binomialExpectedWelfare a2 d2 had2 v2 hv2 ∧
    (1 / 8 : ℝ) * 3 ≤ binomialExpectedRevenue a2 d2 had2 v2 hv2 := by
  have hmono3 : StrictMono (![1, 4, 10] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hmono2 : StrictMono (![3, 8] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using expectedWelfare_floor_ge (N := 3) (T := 3) (by decide)
      strictMono_id (fun i => Fin.le_last i) hmono3 (fun j => by fin_cases j <;> simp)
  · simpa using expectedRevenue_floor_ge (N := 3) (T := 3) (by decide)
      strictMono_id (fun i => Fin.le_last i) hmono3 (fun j => by fin_cases j <;> simp)
  · simpa using binomialExpectedWelfare_ge (N := 2) (T := 2) (by decide)
      strictMono_id (fun _ => le_rfl) hmono2 (fun j => by fin_cases j <;> simp)
  · simpa using binomialExpectedRevenue_ge (N := 2) (T := 2) (by decide)
      strictMono_id (fun _ => le_rfl) hmono2 (fun j => by fin_cases j <;> simp)

/-- Example 16.22 ([Parkes2007], p. 427): late-departure misreport `(1, 2, 6) ↦ (1, 7, 6)` cannot
profit agent `0` under `Auction 3`, and truthful utility is nonnegative with payments matching
critical values. -/
example :
    (secretaryMechanism 2).utility 0 (ex1622EarlyDepProfile 0) ex1622Profile ≤
      (secretaryMechanism 2).utility 0 (ex1622EarlyDepProfile 0) ex1622EarlyDepProfile ∧
    0 ≤ (secretaryMechanism 2).utility 0 (ex1622Profile 0) ex1622Profile ∧
    (secretaryMechanism 2).payment ex1622Profile 0 =
      (secretaryPolicy 2).criticalPayment ex1622Profile 0 := by
  have hupd :
      Function.update ex1622Profile 0 (ex1622EarlyDepProfile 0) = ex1622EarlyDepProfile := by
    ext j; fin_cases j <;> rfl
  refine ⟨?_, secretaryMechanism_isIR 2 0 ex1622Profile,
    secretaryMechanism_payment_eq_criticalPayment 2 ex1622Profile 0⟩
  have h := secretaryMechanism_isDSICNoEarlyArrival (ι := Fin 6) (T := 10) 2 0 ex1622Profile
    (ex1622EarlyDepProfile 0)
    (by simp [AgentType.NoEarlyArrival, ex1622Profile, ex1622EarlyDepProfile])
  rwa [hupd] at h

end CslibFrontierTests.GameTheory.OnlineSecretaryAuction
