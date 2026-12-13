/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.PietrzakVDF
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Concrete Security for Pietrzak's Halving VDF

This module lifts the algebraic halving-fork theorems of
`CslibFrontier.Crypto.Protocols.PietrzakVDF` into concrete `Game.succProbability` bounds and
asymptotic `Cslib.Crypto.Game.Indistinguishable` soundness guarantees over arbitrary group
families `G : ℕ → Type`:

1. **Interactive `k`-round halving protocol & low-order games
   (`VdfProver`, `vdfSoundnessGame`, `vdfLowOrderGame`):** models adaptive probabilistic provers
   interacting over `k n` halving rounds with `Fin (M n)` challenges, alongside concrete
   nontrivial `< M n`-order element finding.
2. **Low-order-free soundness (`succProbability_vdfSoundnessGame_le_of_noSmallOrder`,
   `vdfProtocol_indistinguishable_of_noLowOrder`):** proves that when `G n` has no nontrivial
   element of order `< M n`, any cheating `k n`-round prover succeeds with probability at most
   `k n / M n`, yielding unconditional asymptotic soundness whenever `k n / M n` is negligible.
3. **Single-pass fork-extractor soundness (`vdfForkExtractor`,
   `succProbability_vdfSoundnessGame_le_lowOrder`):** constructs the single-pass non-rewinding
   `k n`-round fork extractor `vdfForkExtractor` (classically deciding `isHonestInstance` via
   `eval` without rewinding the prover), proving the unconditional bound
   `k n / M n + k n * √(Pr[vdfLowOrderGame ... (vdfForkExtractor prover)])` by round induction and
   Cauchy–Schwarz (word-level `IsPPT` certification is tracked in `#4088`, `#5285`, `#5293`).
4. **Order-`2` non-vacuity refutations (`vdfOrderTwoProver`, `succProbability_vdfOrderTwoProver_ge`,
   `not_vdfProtocol_indistinguishable_orderTwo`):** exhibits an explicit `1 / 2` order-`2` attack
   for arbitrary even challenge spaces `M n` whenever `G n` has an element `ω n` of exact order
   `2` (`ω n ≠ 1`, `ω n ^ 2 = 1`), where every odd challenge `r : Fin (M n)` verifies even when
   `1 / M n` is negligible (e.g. `M n = 2 ^ (n + 1)`).

## Main definitions

* `Cslib.Crypto.Protocols.PietrzakVDF.VdfProver`: adaptive stateful `k`-round halving prover.
* `Cslib.Crypto.Protocols.PietrzakVDF.VdfLowOrderAdversary`: adversary searching for a nontrivial
  group element of positive order `< M n`.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfSoundnessGame`: interactive `k`-round cheating-prover
  soundness experiment.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfLowOrderGame`: concrete low-order hardness experiment.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfForkExtractor`: single-pass non-rewinding `k`-round fork
  extractor.
* `Cslib.Crypto.Protocols.PietrzakVDF.NoSmallOrder`: group-wide small-order-free predicate
  (equivalently, every non-identity element satisfies `BatchVerify.NoSmallOrder M`).

## Main results

* `Cslib.Crypto.Protocols.PietrzakVDF.succProbability_vdfSoundnessGame_le_of_noSmallOrder`:
  `k n / M n` soundness bound in groups without `< M n`-order elements.
* `Cslib.Crypto.Protocols.PietrzakVDF.succProbability_vdfSoundnessGame_le_lowOrder`: unconditional
  fork-extraction bound `k n / M n + k n * √(Pr[vdfLowOrderGame ... (vdfForkExtractor prover)])`.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfProtocol_indistinguishable_of_noLowOrder`: unconditional
  asymptotic soundness in groups without `< M n`-order elements.
* `Cslib.Crypto.Protocols.PietrzakVDF.succProbability_vdfOrderTwoProver_ge`,
  `Cslib.Crypto.Protocols.PietrzakVDF.not_vdfProtocol_indistinguishable_orderTwo`: explicit
  `1 / 2` order-`2` concrete and asymptotic refutations for arbitrary even challenge spaces `M n`.
-/

public section

namespace Cslib.Crypto.Protocols.PietrzakVDF

open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

section Games

/-- Adaptive probabilistic prover for the `k`-round Pietrzak halving protocol over group family
`G : ℕ → Type`. At round `m` (counting down remaining rounds), `step n m s` proposes a midpoint
`μ` and state continuation `next : ℕ → State n` receiving the verifier's integer challenge. -/
structure VdfProver (G : ℕ → Type) (k : ℕ → ℕ) where
  /-- Prover state type indexed by security parameter `n`. -/
  State : ℕ → Type
  /-- Samples initial state and claimed VDF instance `(x, y)`. -/
  init : (n : ℕ) → PMF (State n × VdfInstance (G n))
  /-- Emits round midpoint `μ` and challenge-indexed state transition. -/
  step : (n : ℕ) → ℕ → State n → PMF (G n × (ℕ → State n))

/-- Predicate asserting that `inst` claims `y = x ^ (2 ^ (2 ^ rem))` honestly. -/
@[expose] def isHonestInstance {G : Type*} [CommGroup G] (rem : ℕ) (inst : VdfInstance G) :
    Prop :=
  inst.y = eval inst.x (2 ^ rem)

open Classical in
/-- Recursive execution of `rem` remaining halving rounds with challenge space `Fin M`. -/
@[expose] noncomputable def runVdfRounds {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) : ℕ → S → VdfInstance G → PMF Bool
  | 0, _, inst => PMF.pure (decide (inst.y = inst.x ^ 2))
  | m + 1, s, inst => do
    let ⟨μ, next⟩ ← step (m + 1) s
    let r ← PMF.uniformOfFintype (Fin M)
    runVdfRounds M step m (next r.val) (foldInstance inst μ r.val)

open Classical in
/-- Interactive `k n`-round Pietrzak VDF soundness experiment: the prover wins iff it starts with a
false instance (`¬ isHonestInstance (k n) inst`) and convinces the verifier in `runVdfRounds`. -/
@[expose] noncomputable def vdfSoundnessGame (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (prover : VdfProver G k) (n : ℕ) : Game := do
  let ⟨s, inst⟩ ← prover.init n
  let ok ← runVdfRounds (M n) (prover.step n) (k n) s inst
  return ok && decide (¬ isHonestInstance (k n) inst)

/-- Output of a low-order adversary in `G n`: a pair `(u, e)` aiming for `u ≠ 1`, `0 < e < M n`,
and `u ^ e = 1`. -/
abbrev VdfLowOrderAdversary (G : ℕ → Type) : Type :=
  (n : ℕ) → PMF (G n × ℕ)

/-- Predicate checking whether `(u, e)` is a nontrivial element of positive order dividing
`e < M`. -/
@[expose] def isLowOrderWitness {G : Type*} [CommGroup G] (M : ℕ) (u : G) (e : ℕ) : Prop :=
  u ≠ 1 ∧ 0 < e ∧ e < M ∧ u ^ e = 1

open Classical in
/-- Concrete low-order hardness game over group family `G` and exponent bound `M`. -/
@[expose] noncomputable def vdfLowOrderGame (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (M : ℕ → ℕ) (adversary : VdfLowOrderAdversary G) (n : ℕ) : Game := do
  let ⟨u, e⟩ ← adversary n
  return decide (isLowOrderWitness (M n) u e)

/-- Group `G` has no nontrivial element of positive order strictly less than `M` (equivalently,
every `u ≠ 1` satisfies `Cslib.Crypto.Protocols.BatchVerify.NoSmallOrder M u`). -/
@[expose] def NoSmallOrder (G : Type*) [CommGroup G] (M : ℕ) : Prop :=
  ∀ u : G, ∀ e : ℕ, 0 < e → e < M → u ^ e = 1 → u = 1

end Games

section AlgebraicHelpers

private theorem one_div_add_sub_one_le_sum {M : ℕ} (hM : 0 < M) (s : ℕ) :
    (s : ℝ) / M ≤ 1 / M + Real.sqrt (((s * (s - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases s with _ | k
  · simp only [Nat.cast_zero, zero_div, zero_mul]; positivity
  · have hle : (k : ℝ) ≤ Real.sqrt (((((k + 1) * k : ℕ) : ℝ))) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
        Real.le_sqrt_of_sq_le (by nlinarith : ((k : ℝ)) ^ 2 ≤ ((k + 1) * k : ℝ))
    have hdiv := div_le_div_of_nonneg_right hle hMr.le
    rw [show Real.sqrt ((((k + 1) * k : ℕ) : ℝ)) / M =
        Real.sqrt ((((k + 1) * k : ℕ) : ℝ) / ((M : ℝ) ^ 2)) by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hMr.le]] at hdiv
    rw [Nat.succ_sub_one, show ((k + 1 : ℕ) : ℝ) / M = 1 / M + (k : ℝ) / M by
      push_cast; rw [add_div, add_comm]]
    linarith

private theorem sqrt_finset_avg_le {M : ℕ} (hM : 0 < M) (g : Fin M → ℝ) (hg0 : ∀ r, 0 ≤ g r) :
    (∑ r : Fin M, Real.sqrt (g r)) / M ≤ Real.sqrt ((∑ r : Fin M, g r) / M) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hB : 0 ≤ (∑ r : Fin M, g r) / M :=
    div_nonneg (Finset.sum_nonneg fun r _ => hg0 r) hMr.le
  have hcs := Finset.sum_sqrt_le_card_mul_sqrt (Finset.univ : Finset (Fin M)) (F := g)
    (fun r _ => hg0 r) hB (by simp [mul_div_cancel₀ _ hMr.ne'])
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  exact (div_le_iff₀ hMr).mpr (by simpa [mul_comm] using hcs)

private theorem sum_ite_mem_add_le {M : ℕ} (Sfin : Finset (Fin M)) {c : ℝ} (hc : 0 ≤ c) :
    ∑ r : Fin M, (if r ∈ Sfin then (1 : ℝ) else c) ≤ Sfin.card + M * c := by
  calc ∑ r : Fin M, (if r ∈ Sfin then (1 : ℝ) else c)
      ≤ ∑ r : Fin M, ((if r ∈ Sfin then (1 : ℝ) else 0) + c) :=
        Finset.sum_le_sum fun r _ => by
          split_ifs
          · exact le_add_of_nonneg_right hc
          · rw [zero_add]
    _ = Sfin.card + M * c := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp

end AlgebraicHelpers

section ForkWitnesses

open Classical in
private noncomputable def honestFoldSet {G : Type} [CommGroup G] (M m : ℕ)
    (inst : VdfInstance G) (μ : G) : Finset (Fin M) :=
  Finset.univ.filter fun r : Fin M => isHonestInstance m (foldInstance inst μ r.val)

private theorem mem_honestFoldSet {G : Type} [CommGroup G] {M m : ℕ}
    {inst : VdfInstance G} {μ : G} {r : Fin M} :
    r ∈ honestFoldSet M m inst μ ↔ isHonestInstance m (foldInstance inst μ r.val) := by
  classical
  simp [honestFoldSet]

private theorem halving_lowOrderWitness_of_ne {G : Type} [CommGroup G] {M m : ℕ}
    (inst : VdfInstance G) (μ : G) (r₁ r₂ : Fin M)
    (hDis : ¬ isHonestInstance (m + 1) inst)
    (h₁ : isHonestInstance m (foldInstance inst μ r₁.val))
    (h₂ : isHonestInstance m (foldInstance inst μ r₂.val))
    (hne : r₁ ≠ r₂) :
    isLowOrderWitness M (μ * (eval inst.x (2 ^ m))⁻¹)
      (Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ))) := by
  have hne_val : r₁.val ≠ r₂.val := Fin.val_ne_of_ne hne
  have hpos : 0 < Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) := by omega
  have hlt : Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) < M := by omega
  have hfork : inst.y ≠ eval inst.x (2 * 2 ^ m) := by
    simpa [isHonestInstance, pow_succ, mul_comm 2 (2 ^ m)] using hDis
  rcases lt_or_gt_of_ne hne_val with h12 | h21
  · obtain ⟨_, hu1, hpow⟩ := halving_lowOrder_of_fork inst (2 ^ m) hfork h12 h₁ h₂
    have habs : Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) = r₂.val - r₁.val := by omega
    exact ⟨hu1, hpos, hlt, habs ▸ hpow⟩
  · obtain ⟨_, hu1, hpow⟩ := halving_lowOrder_of_fork inst (2 ^ m) hfork h21 h₂ h₁
    have habs : Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) = r₁.val - r₂.val := by omega
    exact ⟨hu1, hpos, hlt, habs ▸ hpow⟩

end ForkWitnesses

section ComputationalLowOrder

open Classical in
private noncomputable def runVdfForkExtractor {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) : ℕ → S → VdfInstance G → PMF (G × ℕ)
  | 0, _, inst => PMF.pure (inst.x, 0)
  | m + 1, s, inst => do
    let ⟨μ, next⟩ ← step (m + 1) s
    let r₁ ← PMF.uniformOfFintype (Fin M)
    let r₂ ← PMF.uniformOfFintype (Fin M)
    if ¬ isHonestInstance (m + 1) inst ∧
        isHonestInstance m (foldInstance inst μ r₁.val) ∧
        isHonestInstance m (foldInstance inst μ r₂.val) ∧ r₁ ≠ r₂ then
      PMF.pure (μ * (eval inst.x (2 ^ m))⁻¹, Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)))
    else
      runVdfForkExtractor M step m (next r₁.val) (foldInstance inst μ r₁.val)

open Classical in
private noncomputable def forkStepBranch {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (p : G × (ℕ → S)) (r₁ r₂ : Fin M) : PMF (G × ℕ) :=
  if ¬ isHonestInstance (m + 1) inst ∧
      isHonestInstance m (foldInstance inst p.1 r₁.val) ∧
      isHonestInstance m (foldInstance inst p.1 r₂.val) ∧ r₁ ≠ r₂ then
    PMF.pure (p.1 * (eval inst.x (2 ^ m))⁻¹, Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)))
  else
    runVdfForkExtractor M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)

/-- Single-pass non-rewinding `k n`-round low-order adversary extracted from an interactive
`VdfProver` (classically deciding `isHonestInstance` via `eval`). -/
noncomputable def vdfForkExtractor {G : ℕ → Type} [∀ n, CommGroup (G n)]
    {k M : ℕ → ℕ} [∀ n, NeZero (M n)] (prover : VdfProver G k) :
    VdfLowOrderAdversary G := fun n => do
  let ⟨s, inst⟩ ← prover.init n
  runVdfForkExtractor (M n) (prover.step n) (k n) s inst

open Classical in
private noncomputable def lowOrderProb {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (rem : ℕ) (s : S) (inst : VdfInstance G) : ℝ :=
  (((runVdfForkExtractor M step rem s inst).map fun q =>
    decide (isLowOrderWitness M q.1 q.2)) true).toReal

private noncomputable def roundExtractReal {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (p : G × (ℕ → S)) : ℝ :=
  let Sfin := honestFoldSet M m inst p.1
  (((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2)) +
    (∑ r₁ : Fin M, if r₁ ∈ Sfin then 0 else
      lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) / M

private theorem round_step_cauchy_schwarz {M m : ℕ} (hM : 0 < M)
    (Sfin : Finset (Fin M)) (a f : Fin M → ℝ)
    (ha1 : ∀ r ∈ Sfin, a r ≤ 1) (hf0 : ∀ r, 0 ≤ f r)
    (ha_ind : ∀ r ∉ Sfin, a r ≤ (m : ℝ) / M + (m : ℝ) * Real.sqrt (f r)) :
    (∑ r : Fin M, a r) / M ≤
      ((m + 1 : ℕ) : ℝ) / M + ((m + 1 : ℕ) : ℝ) * Real.sqrt
        ((((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2)) +
          (∑ r : Fin M, if r ∈ Sfin then 0 else f r) / M) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let g (r : Fin M) : ℝ := if r ∈ Sfin then 0 else f r
  have hg0 : ∀ r, 0 ≤ g r := fun r => by by_cases hr : r ∈ Sfin <;> simp [g, hr, hf0 r]
  have hsum : ∑ r : Fin M, a r ≤
      Sfin.card + M * ((m : ℝ) / M) + (m : ℝ) * ∑ r : Fin M, Real.sqrt (g r) := by
    have h1 : ∑ r : Fin M, a r ≤
        ∑ r : Fin M, ((if r ∈ Sfin then (1 : ℝ) else (m : ℝ) / M) + (m : ℝ) * Real.sqrt (g r)) :=
      Finset.sum_le_sum fun r _ => by by_cases hr : r ∈ Sfin <;> simp [g, hr, ha1, ha_ind]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith [h1, sum_ite_mem_add_le Sfin (by positivity : (0 : ℝ) ≤ (m : ℝ) / M)]
  have havg := div_le_div_of_nonneg_right hsum hMr.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hMr.ne', mul_div_assoc] at havg
  let c₁ : ℝ := (((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2))
  let c₂ : ℝ := (∑ r : Fin M, g r) / M
  have hc₁ : Real.sqrt c₁ ≤ Real.sqrt (c₁ + c₂) :=
    Real.sqrt_le_sqrt
      (le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun r _ => hg0 r) hMr.le))
  have hc₂ : Real.sqrt c₂ ≤ Real.sqrt (c₁ + c₂) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have hm1 : (1 : ℝ) / M + (m : ℝ) / M = ((m + 1 : ℕ) : ℝ) / M := by
    push_cast
    ring
  have hm2 : Real.sqrt (c₁ + c₂) + (m : ℝ) * Real.sqrt (c₁ + c₂) =
      ((m + 1 : ℕ) : ℝ) * Real.sqrt (c₁ + c₂) := by
    push_cast
    ring
  have hcm :=
    mul_le_mul_of_nonneg_left ((sqrt_finset_avg_le hM g hg0).trans hc₂) (Nat.cast_nonneg m)
  linarith [havg, one_div_add_sub_one_le_sum hM Sfin.card, hc₁, hcm, hm1, hm2]

open Classical in
private theorem roundExtractReal_le_step {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (hDis : ¬ isHonestInstance (m + 1) inst) (p : G × (ℕ → S)) :
    roundExtractReal M step m inst p ≤
      𝔼 r₁ : Fin M, 𝔼 r₂ : Fin M,
        (((forkStepBranch M step m inst p r₁ r₂).map
          fun q => decide (isLowOrderWitness M q.1 q.2)) true).toReal := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let Sfin := honestFoldSet M m inst p.1
  have hinner (r₁ : Fin M) :
      (if r₁ ∈ Sfin then ((Sfin.card - 1 : ℕ) : ℝ) / M
       else lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) ≤
      𝔼 r₂ : Fin M,
        (((forkStepBranch M step m inst p r₁ r₂).map
          fun q => decide (isLowOrderWitness M q.1 q.2)) true).toReal := by
    by_cases hr₁ : r₁ ∈ Sfin
    · simp only [hr₁, ↓reduceIte, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      refine div_le_div_of_nonneg_right ?_ hMr.le
      rw [show ((Sfin.card - 1 : ℕ) : ℝ) = ∑ _r₂ ∈ Sfin.erase r₁, (1 : ℝ) by
        simp [Finset.card_erase_of_mem hr₁]]
      refine (Finset.sum_le_sum fun r₂ hr₂ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Sfin.erase r₁))
          fun _ _ _ => ENNReal.toReal_nonneg)
      have hr₂' := Finset.mem_erase.mp hr₂
      have hw := halving_lowOrderWitness_of_ne inst p.1 r₁ r₂ hDis (mem_honestFoldSet.mp hr₁)
        (mem_honestFoldSet.mp hr₂'.2) hr₂'.1.symm
      dsimp only [forkStepBranch]
      split_ifs with hcond
      · simp [hw]
      · exact absurd ⟨hDis, mem_honestFoldSet.mp hr₁, mem_honestFoldSet.mp hr₂'.2, hr₂'.1.symm⟩
          hcond
    · simp [forkStepBranch, hr₁, mt mem_honestFoldSet.mpr hr₁, lowOrderProb, Finset.expect_const]
  refine (Finset.expect_le_expect fun r₁ _ => hinner r₁).trans' (le_of_eq ?_)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  dsimp only [roundExtractReal]
  have hsplit : (∑ r₁ : Fin M, (if r₁ ∈ Sfin then ((Sfin.card - 1 : ℕ) : ℝ) / M
      else lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val))) / M =
      (∑ r₁ : Fin M, if r₁ ∈ Sfin then ((Sfin.card - 1 : ℕ) : ℝ) / M else 0) / M +
      (∑ r₁ : Fin M, if r₁ ∈ Sfin then 0
        else lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) / M := by
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / (M : ℝ)) (Finset.sum_congr rfl fun r₁ _ => by split_ifs <;> ring)
  rw [hsplit]
  simp only [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const_zero, add_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  push_cast
  field_simp [hMr.ne']
  rfl

open Classical in
private theorem runVdfRounds_succProbability_le_lowOrder {G S : Type} [CommGroup G]
    (M : ℕ) [NeZero M] (step : ℕ → S → PMF (G × (ℕ → S))) :
    ∀ (rem : ℕ) (s : S) (inst : VdfInstance G), ¬ isHonestInstance rem inst →
      (runVdfRounds M step rem s inst true).toReal ≤
        (rem : ℝ) / (M : ℝ) + (rem : ℝ) * Real.sqrt (lowOrderProb M step rem s inst)
  | 0, _, inst, hDis => by
    simp only [runVdfRounds, PMF.pure_apply, isHonestInstance, eval, pow_zero, pow_one] at hDis ⊢
    simp [hDis]
  | m + 1, s, inst, hDis => by
    have hM := NeZero.pos M
    let stepScore (p : G × (ℕ → S)) : ℝ :=
      𝔼 r₁ : Fin M, 𝔼 r₂ : Fin M,
        (((forkStepBranch M step m inst p r₁ r₂).map
          fun q => decide (isLowOrderWitness M q.1 q.2)) true).toReal
    have hstep_le (p : G × (ℕ → S)) : stepScore p ≤ 1 :=
      (Finset.expect_le_expect fun _ _ => (Finset.expect_le_expect fun _ _ =>
        toReal_apply_le_one _ _).trans_eq (Finset.expect_const Finset.univ_nonempty _)).trans_eq
        (Finset.expect_const Finset.univ_nonempty _)
    have hre0 (p : G × (ℕ → S)) : 0 ≤ roundExtractReal M step m inst p :=
      add_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun r _ => by
        split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) (Nat.cast_nonneg M))
    have hre_step (p : G × (ℕ → S)) : roundExtractReal M step m inst p ≤ stepScore p :=
      roundExtractReal_le_step M step m inst hDis p
    have hre_le (p : G × (ℕ → S)) : roundExtractReal M step m inst p ≤ 1 :=
      (hre_step p).trans (hstep_le p)
    have hlow_ge : (∑' p, (step (m + 1) s p).toReal * roundExtractReal M step m inst p) ≤
        lowOrderProb M step (m + 1) s inst := by
      have hlow_eq : lowOrderProb M step (m + 1) s inst =
          ∑' p : G × (ℕ → S), (step (m + 1) s p).toReal * stepScore p := by
        simp only [lowOrderProb, runVdfForkExtractor, monad_bind_eq_bind, PMF.map_bind, stepScore]
        rw [bind_apply_toReal_tsum]
        refine tsum_congr fun p => congrArg _ ?_
        rw [toReal_uniformOfFintype_bind_apply]
        refine Finset.expect_congr rfl fun r₁ _ => ?_
        rw [toReal_uniformOfFintype_bind_apply]
        exact Finset.expect_congr rfl fun r₂ _ => by simp only [forkStepBranch]
      rw [hlow_eq]
      exact tsum_toReal_mul_mono_support (step (m + 1) s)
        (summable_toReal_mul_of_abs_le _ _ (C := 1) fun p _ =>
          (abs_of_nonneg (hre0 p)).trans_le (hre_le p))
        (summable_toReal_mul_of_abs_le _ _ (C := 1) fun p _ =>
          (abs_of_nonneg (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
            ENNReal.toReal_nonneg)).trans_le (hstep_le p)) fun p _ => hre_step p
    simp only [runVdfRounds, monad_bind_eq_bind]
    rw [bind_apply_toReal_tsum]
    refine (tsum_toReal_mul_le_affine_of_support (step (m + 1) s)
      (a := ((m + 1 : ℕ) : ℝ) / (M : ℝ)) (b := ((m + 1 : ℕ) : ℝ))
      (summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ =>
        (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one _ _))
      (summable_toReal_mul_of_abs_le _ _ (C := 1) fun p _ =>
        (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_one.mpr (hre_le p)))
      fun p _ => ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((tsum_mul_sqrt_le_sqrt_tsum (step (m + 1) s) 1 hre0 hre_le).trans
          (Real.sqrt_le_sqrt hlow_ge)) (Nat.cast_nonneg _)))
    rw [toReal_uniformOfFintype_bind_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    exact round_step_cauchy_schwarz hM (honestFoldSet M m inst p.1)
      (fun r => (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true).toReal)
      (fun r => lowOrderProb M step m (p.2 r.val) (foldInstance inst p.1 r.val))
      (fun _ _ => toReal_apply_le_one _ _) (fun _ => ENNReal.toReal_nonneg)
      (fun r hr => runVdfRounds_succProbability_le_lowOrder M step m _ _
        (mt mem_honestFoldSet.mpr hr))

/-- When `G n` has no nontrivial `< M n`-order elements, `vdfLowOrderGame` always returns
`false`. -/
theorem vdfLowOrderGame_eq_pure_false_of_noSmallOrder (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (M : ℕ → ℕ) (adv : VdfLowOrderAdversary G) {n : ℕ} (hNo : NoSmallOrder (G n) (M n)) :
    vdfLowOrderGame G M adv n = PMF.pure false := by
  classical
  have hfalse : ∀ q : G n × ℕ, ¬ isLowOrderWitness (M n) q.1 q.2 :=
    fun q ⟨hu, hp, hl, hpow⟩ => hu (hNo q.1 q.2 hp hl hpow)
  simp only [vdfLowOrderGame, monad_bind_eq_bind, monad_pure_eq_pure]
  conv_lhs => arg 2; ext q; rw [decide_eq_false (hfalse q)]
  exact PMF.bind_const _ _

open Classical in
/-- **Unconditional fork-extraction soundness bound:** every adaptive `k n`-round cheating prover
succeeds in `vdfSoundnessGame` with probability at most
`k n / M n + k n * √(succProbability (vdfLowOrderGame G M (vdfForkExtractor prover) n))`.
Concrete `PMF`-level reduction lemma without a word-level `IsPPT` certificate
(`#4088`, `#5285`, `#5293`). -/
theorem succProbability_vdfSoundnessGame_le_lowOrder (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (prover : VdfProver G k) (n : ℕ) :
    Game.succProbability (vdfSoundnessGame G k M prover n) ≤
      (k n : ℝ≥0) / (M n : ℝ≥0) +
        (k n : ℝ≥0) * Real.toNNReal (Real.sqrt
          (Game.succProbability (vdfLowOrderGame G M (vdfForkExtractor (M := M) prover) n))) := by
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_natCast, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Game.coe_succProbability]
  have hlow : ((vdfLowOrderGame G M (vdfForkExtractor (M := M) prover) n) true).toReal =
      ∑' x : prover.State n × VdfInstance (G n), (prover.init n x).toReal *
        lowOrderProb (M n) (prover.step n) (k n) x.1 x.2 := by
    simp only [vdfLowOrderGame, vdfForkExtractor, monad_bind_eq_bind, monad_pure_eq_pure,
      PMF.bind_bind]
    rw [bind_apply_toReal_tsum]
    refine tsum_congr fun x => congrArg _ ?_
    rw [lowOrderProb, ← PMF.bind_pure_comp]
    rfl
  rw [hlow]
  simp only [vdfSoundnessGame, monad_bind_eq_bind, monad_pure_eq_pure]
  rw [bind_apply_toReal_tsum]
  refine (tsum_toReal_mul_le_affine_of_support (prover.init n)
    (a := (k n : ℝ) / (M n : ℝ)) (b := (k n : ℝ))
    (summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ =>
      (abs_of_nonneg ENNReal.toReal_nonneg).trans_le (toReal_apply_le_one _ _))
    (summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ =>
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le
        (Real.sqrt_le_one.mpr (toReal_apply_le_one _ _)))
    fun x _ => ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tsum_mul_sqrt_le_sqrt_tsum (prover.init n) 1 (fun _ => ENNReal.toReal_nonneg)
        (fun _ => toReal_apply_le_one _ _)) (Nat.cast_nonneg _)))
  rw [bind_apply_toReal, Fintype.sum_bool]
  by_cases hH : isHonestInstance (k n) x.2
  · simp only [hH, not_true_eq_false, decide_false, Bool.and_false, PMF.pure_apply_of_ne false true
      (by decide), ENNReal.toReal_zero, mul_zero, add_zero]
    positivity
  · simp only [hH, not_false_eq_true, decide_true, Bool.and_true, PMF.pure_apply_self,
      PMF.pure_apply_of_ne false true (by decide), ENNReal.toReal_one, ENNReal.toReal_zero,
      mul_one, mul_zero, add_zero]
    exact runVdfRounds_succProbability_le_lowOrder (M n) (prover.step n) (k n) x.1 x.2 hH

/-- **Low-order-free soundness:** when `G n` has no nontrivial `< M n`-order elements, every
adaptive `k n`-round prover cheating on `vdfSoundnessGame` succeeds with probability at most
`k n / M n`. -/
theorem succProbability_vdfSoundnessGame_le_of_noSmallOrder (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (prover : VdfProver G k) (n : ℕ)
    (hNo : NoSmallOrder (G n) (M n)) :
    Game.succProbability (vdfSoundnessGame G k M prover n) ≤
      (k n : ℝ≥0) / (M n : ℝ≥0) := by
  have hlow := succProbability_vdfSoundnessGame_le_lowOrder G k M prover n
  rw [vdfLowOrderGame_eq_pure_false_of_noSmallOrder G M _ hNo] at hlow
  simpa [Game.succProbability, PMF.pure_apply] using hlow

end ComputationalLowOrder

section AsymptoticAndNonVacuity

/-- **Unconditional low-order-free asymptotic soundness:** whenever `G n` has no nontrivial
element of positive order `< M n` and `k n / M n` is negligible, `vdfSoundnessGame` is
asymptotically indistinguishable from `PMF.pure false` against arbitrary provers. -/
theorem vdfProtocol_indistinguishable_of_noLowOrder (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (hNo : ∀ n, NoSmallOrder (G n) (M n))
    (hNegl : Negligible (fun n => (k n : ℝ≥0) / (M n : ℝ≥0))) :
    Game.Indistinguishable (vdfSoundnessGame G k M) (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  intro prover _
  exact negligible_of_le hNegl fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_vdfSoundnessGame_le_of_noSmallOrder G k M prover n (hNo n)

/-- Deterministic `1`-round prover attacking `vdfSoundnessGame` with probability `1 / 2` for any
even challenge space `M n` using an element `ω : G n` of exact order `2` (`ω ≠ 1`, `ω ^ 2 = 1`)
and false claim `inst = ⟨1, ω⟩`. -/
@[expose] noncomputable def vdfOrderTwoProver (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (ω : ∀ n, G n) : VdfProver G (fun _ => 1) where
  State := fun _ => Unit
  init := fun n => PMF.pure ((), ⟨1, ω n⟩)
  step := fun n _ _ => PMF.pure (ω n, fun (_ : ℕ) => ())

/-- **Concrete `1 / 2` order-`2` attack for any even challenge space `M n`:** whenever `ω n` has
exact order `2` (`ω n ≠ 1`, `ω n ^ 2 = 1`), every odd challenge `r : Fin (M n)` passes the final
check `(ω n) ^ (r.val + 1) = (ω n) ^ 2`, giving success probability at least `1 / 2` even when
`1 / M n` is negligible. -/
theorem succProbability_vdfOrderTwoProver_ge (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (M : ℕ → ℕ) [∀ n, NeZero (M n)] (ω : ∀ n, G n) (n : ℕ)
    (hEven : Even (M n)) (hNe : ω n ≠ 1) (hSq : ω n ^ 2 = 1) :
    (1 : ℝ≥0) / 2 ≤ Game.succProbability (vdfSoundnessGame G (fun _ => 1) M
      (vdfOrderTwoProver G ω) n) := by
  classical
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability]
  push_cast
  have hdis : ¬ isHonestInstance 1 (⟨1, ω n⟩ : VdfInstance (G n)) := by
    simp [isHonestInstance, eval, hNe]
  have hgame : vdfSoundnessGame G (fun _ => 1) M (vdfOrderTwoProver G ω) n =
      (PMF.uniformOfFintype (Fin (M n))).bind fun r =>
        PMF.pure (decide ((foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).y =
          (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).x ^ 2)) := by
    simp only [vdfSoundnessGame, vdfOrderTwoProver, runVdfRounds, monad_bind_eq_bind,
      monad_pure_eq_pure, PMF.pure_bind, PMF.bind_bind, hdis, not_false_eq_true, decide_true,
      Bool.and_true]
  rw [hgame, toReal_uniformOfFintype_bind_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rcases hEven with ⟨t, ht⟩
  have hMp : (0 : ℝ) < M n := Nat.cast_pos.mpr (NeZero.pos (M n))
  let f : Fin t → Fin (M n) := fun i => ⟨2 * i.val + 1, by omega⟩
  have hfinj : Function.Injective f := fun i j hij =>
    Fin.ext (by have := congrArg Fin.val hij; dsimp only [f] at this; omega)
  let odds : Finset (Fin (M n)) := Finset.univ.image f
  have hcard : (odds.card : ℝ) = t := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hsum : (t : ℝ) ≤ ∑ r : Fin (M n),
      (PMF.pure (decide ((foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).y =
        (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).x ^ 2)) true).toReal := by
    calc (t : ℝ) = ∑ _r ∈ odds, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ r ∈ odds, (PMF.pure (decide ((foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n)
            r.val).y = (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) r.val).x ^ 2))
            true).toReal := by
          refine Finset.sum_le_sum fun r hr => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
          have hok : (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) (f i).val).y =
              (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) (f i).val).x ^ 2 := by
            simp only [f, foldInstance, one_pow, one_mul, ← pow_succ,
              show 2 * i.val + 1 + 1 = 2 * (i.val + 1) by omega, pow_mul, hSq, one_pow]
          simp [hok]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => ENNReal.toReal_nonneg
  have ht0 : t ≠ 0 := by have := NeZero.ne (M n); omega
  have hhalf : (1 : ℝ) / 2 = (t : ℝ) / (M n : ℝ) := by
    rw [ht]; push_cast; field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht0]
    ring
  rw [hhalf]
  exact div_le_div_of_nonneg_right hsum hMp.le

/-- **Asymptotic order-`2` non-vacuity refutation:** for any even challenge space schedule `M n`
(including exponentially large `M n = 2 ^ (n + 1)`), any group family possessing an element `ω n`
of exact order `2` fails asymptotic soundness with constant probability at least `1 / 2`. -/
theorem not_vdfProtocol_indistinguishable_orderTwo (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (M : ℕ → ℕ) [∀ n, NeZero (M n)] (hEven : ∀ n, Even (M n))
    (ω : ∀ n, G n) (hNe : ∀ n, ω n ≠ 1) (hSq : ∀ n, ω n ^ 2 = 1) :
    ¬ Game.Indistinguishable (vdfSoundnessGame G (fun _ => 1) M)
        (fun _ _ => PMF.pure false) (fun _ => True) := by
  intro h
  have hneg := h (vdfOrderTwoProver G ω) trivial
  have hpos : (1 : ℝ≥0) / 2 ≠ 0 := by norm_num
  exact not_negligible_const hpos (negligible_of_le hneg fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_vdfOrderTwoProver_ge G M ω n (hEven n) (hNe n) (hSq n))

end AsymptoticAndNonVacuity

end Cslib.Crypto.Protocols.PietrzakVDF
