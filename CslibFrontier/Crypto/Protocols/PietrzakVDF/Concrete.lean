/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PietrzakVDF
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Concrete Security for Pietrzak's Halving VDF

This module lifts the algebraic halving-fork theorems of
`CslibFrontier.Crypto.Protocols.PietrzakVDF` into concrete resource-indexed
`Cslib.Crypto.Game.SuccWithin` and asymptotic `Cslib.Crypto.Game.Indistinguishable` soundness
bounds over arbitrary group families `G : ℕ → Type`:

1. **Interactive `k`-round halving protocol & low-order games
   (`VdfProver`, `vdfSoundnessGame`, `vdfLowOrderGame`):** models adaptive probabilistic provers
   interacting over `k n` halving rounds with `Fin (M n)` challenges, alongside concrete
   nontrivial `< M n`-order element finding.
2. **Exact low-order-free soundness (`vdfProtocol_succWithin_of_noLowOrder`):** proves that when
   `G n` has no nontrivial element of order `< M n`, any `k n`-round prover cheating on a false
   claim `(inst.x, inst.y)` (`inst.y ≠ eval inst.x (2 ^ k n)`) succeeds with probability at most
   `k n / M n`.
3. **Conditional low-order soundness reduction step helper (`vdfForkExtractor`,
   `vdfProtocol_succWithin_of_reduction_le`):** constructs an explicit `k n`-round rewinding fork
   extractor making `1` prover step and `2` challenges per round (calling
   `halving_lowOrder_of_fork`) and proves by round induction and Cauchy–Schwarz that any cheating
   prover succeeds with probability at most `k n / M n + k n * Real.sqrt (εLO n ...)`, conditional
   on caller-supplied resource preservation `hMap` for `vdfForkExtractor`.
4. **Unconditional low-order-free asymptotic soundness and non-vacuity
   (`vdfProtocol_indistinguishable_of_noLowOrder`, `not_vdf_succWithin_orderTwo_half`):** recovers
   unconditional asymptotic soundness when `NoSmallOrder (G n) (M n)` and `k n / M n` is
   negligible, and exhibits an explicit `1 / 2` order-`2` attack over `(ZMod 7)ˣ` showing the
   `k / M` term is sharp at `M = 2`.

## Main definitions

* `Cslib.Crypto.Protocols.PietrzakVDF.VdfProver`: adaptive stateful `k`-round halving prover.
* `Cslib.Crypto.Protocols.PietrzakVDF.VdfLowOrderAdversary`: adversary searching for a nontrivial
  group element of positive order `< M n`.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfSoundnessGame`: interactive `k`-round cheating-prover
  soundness experiment.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfLowOrderGame`: concrete low-order hardness experiment.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfForkExtractor`: single-pass `k`-round fork extractor.

## Main results

* `Cslib.Crypto.Protocols.PietrzakVDF.vdfProtocol_succWithin_of_noLowOrder`: exact `k n / M n`
  soundness bound in groups without `< M n`-order elements.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfProtocol_succWithin_of_reduction_le`: algebraic step
  helper for `vdfForkExtractor` conditional on `WithinLO` preservation `hMap`.
* `Cslib.Crypto.Protocols.PietrzakVDF.vdfProtocol_indistinguishable_of_noLowOrder`: unconditional
  asymptotic soundness in groups without `< M n`-order elements.
* `Cslib.Crypto.Protocols.PietrzakVDF.not_vdf_succWithin_orderTwo_half`: explicit `1 / 2` order-`2`
  refutation when `-1 ≠ 1` in `G n`.
-/

public section

namespace Cslib.Crypto.Protocols.PietrzakVDF

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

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
@[expose] def isHonestInstance {G : Type} [CommGroup G] (rem : ℕ) (inst : VdfInstance G) :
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
@[expose] def isLowOrderWitness {G : Type} [CommGroup G] (M : ℕ) (u : G) (e : ℕ) : Prop :=
  u ≠ 1 ∧ 0 < e ∧ e < M ∧ u ^ e = 1

open Classical in
/-- Concrete low-order hardness game over group family `G` and exponent bound `M`. -/
@[expose] noncomputable def vdfLowOrderGame (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (M : ℕ → ℕ) (adversary : VdfLowOrderAdversary G) (n : ℕ) : Game := do
  let ⟨u, e⟩ ← adversary n
  return decide (isLowOrderWitness (M n) u e)

/-- Group `G` has no nontrivial element of positive order strictly less than `M`. -/
@[expose] def NoSmallOrder (G : Type) [CommGroup G] (M : ℕ) : Prop :=
  ∀ u : G, ∀ e : ℕ, 0 < e → e < M → u ^ e = 1 → u = 1

end Games

section AlgebraicHelpers

private theorem one_div_add_sub_one_le_sum {M : ℕ} (hM : 0 < M) (s : ℕ) :
    (s : ℝ) / M ≤ 1 / M + Real.sqrt (((s * (s - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases s with _ | k
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    positivity
  · have hsq : ((k : ℝ)) ^ 2 ≤ ((k + 1) * k : ℝ) := by nlinarith
    have hle : (k : ℝ) ≤ Real.sqrt (((((k + 1) * k : ℕ) : ℝ))) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using Real.le_sqrt_of_sq_le hsq
    have hdiv := div_le_div_of_nonneg_right hle hMr.le
    have hrhs : Real.sqrt ((((k + 1) * k : ℕ) : ℝ)) / M =
        Real.sqrt ((((k + 1) * k : ℕ) : ℝ) / ((M : ℝ) ^ 2)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hMr.le]
    rw [hrhs] at hdiv
    have hadd : ((k + 1 : ℕ) : ℝ) / M = 1 / M + (k : ℝ) / M := by
      push_cast; rw [add_div, add_comm]
    rw [Nat.succ_sub_one, hadd]
    linarith [hdiv]

private theorem real_pmf_expectation_sqrt_le {α : Type} (p : PMF α) (f : α → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    (∑' a : α, (p a).toReal * Real.sqrt (f a)) ≤
      Real.sqrt (∑' a : α, (p a).toReal * f a) := by
  have h := Cslib.Probability.PMF.sq_tsum_le_tsum_sq p (g := fun a => Real.sqrt (f a))
    (fun _ => Real.sqrt_nonneg _) fun a => Real.sqrt_le_one.mpr (hf1 a)
  simp only [Real.sq_sqrt (hf0 _)] at h
  exact Real.le_sqrt_of_sq_le h

private theorem sqrt_finset_avg_le {M : ℕ} (hM : 0 < M) (g : Fin M → ℝ) (hg0 : ∀ r, 0 ≤ g r) :
    (∑ r : Fin M, Real.sqrt (g r)) / M ≤ Real.sqrt ((∑ r : Fin M, g r) / M) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun _ => (1 : ℝ)) (fun r => Real.sqrt (g r))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hsq : ∑ r : Fin M, (Real.sqrt (g r)) ^ 2 = ∑ r : Fin M, g r :=
    Finset.sum_congr rfl fun r _ => Real.sq_sqrt (hg0 r)
  rw [hsq] at hcs
  rw [div_pow, div_le_div_iff₀ (by positivity) hMr]
  nlinarith

private theorem one_mul_sqrt_add_mul_sqrt_le (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + (m : ℝ) * Real.sqrt b ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt (a + b) := by
  have hr : ((m + 1 : ℕ) : ℝ) * Real.sqrt (a + b) =
      Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 * (a + b)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hr]
  refine Real.le_sqrt_of_sq_le ?_
  have hm := sq_nonneg ((m : ℝ) * Real.sqrt a - Real.sqrt b)
  have h1 : (Real.sqrt a + (m : ℝ) * Real.sqrt b) ^ 2 =
      a + 2 * (m : ℝ) * (Real.sqrt a * Real.sqrt b) + (m : ℝ) ^ 2 * b := by
    ring_nf; rw [Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  have h2 : a + ((m : ℝ) ^ 2 * a + b) + (m : ℝ) ^ 2 * b = (1 + (m : ℝ) ^ 2) * (a + b) := by ring
  have h3 : (1 + (m : ℝ) ^ 2) * (a + b) ≤ (((m + 1 : ℕ) : ℝ) ^ 2) * (a + b) := by
    cast_nlinarith
  have h4 : 2 * (m : ℝ) * (Real.sqrt a * Real.sqrt b) ≤ (m : ℝ) ^ 2 * a + b := by
    have hs := sq_nonneg ((m : ℝ) * Real.sqrt a - Real.sqrt b)
    have hsq : ((m : ℝ) * Real.sqrt a - Real.sqrt b) ^ 2 =
        (m : ℝ) ^ 2 * (Real.sqrt a) ^ 2 - 2 * (m : ℝ) * (Real.sqrt a * Real.sqrt b) +
        (Real.sqrt b) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb] at hs
    linarith
  linarith

private theorem abs_sub_lt_of_ne_fin {M : ℕ} {r₁ r₂ : Fin M} (hne : r₁ ≠ r₂) :
    0 < Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) ∧
      Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) < M := by
  have hne_val : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
  omega

private theorem sum_pmf_add_split {α : Type} (p : PMF α) (f : α → ℝ) (_hf0 : ∀ a, 0 ≤ f a)
    (hf1 : ∀ a, f a ≤ 1) (c d : ℝ) :
    (∑' a : α, (p a).toReal * (c + d * Real.sqrt (f a))) =
      c + d * ∑' a : α, (p a).toReal * Real.sqrt (f a) := by
  have ha1 := (PMF.summable_toReal p).mul_right c
  have ha2 : Summable fun a => d * ((p a).toReal * Real.sqrt (f a)) :=
    (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.sqrt_le_one.mpr (hf1 a)))
      (PMF.summable_toReal p)).mul_left _
  have heq : (fun a => (p a).toReal * (c + d * Real.sqrt (f a))) =
      fun a => (p a).toReal * c + d * ((p a).toReal * Real.sqrt (f a)) := funext fun a => by ring
  rw [heq, ha1.tsum_add ha2, tsum_mul_right, PMF.tsum_toReal, one_mul, tsum_mul_left]

end AlgebraicHelpers

section ExactSoundness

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
  have ⟨hpos, hlt⟩ := abs_sub_lt_of_ne_fin hne
  have hfork : inst.y ≠ eval inst.x (2 * 2 ^ m) := by
    simpa [isHonestInstance, pow_succ, mul_comm 2 (2 ^ m)] using hDis
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
  · obtain ⟨_, hu1, hpow⟩ := halving_lowOrder_of_fork inst (2 ^ m) hfork h12 h₁ h₂
    have habs : Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) = r₂.val - r₁.val := by omega
    exact ⟨hu1, hpos, hlt, habs ▸ hpow⟩
  · obtain ⟨_, hu1, hpow⟩ := halving_lowOrder_of_fork inst (2 ^ m) hfork h21 h₂ h₁
    have habs : Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)) = r₁.val - r₂.val := by omega
    exact ⟨hu1, hpos, hlt, habs ▸ hpow⟩

private theorem noSmallOrder_at_most_one_honest {G : Type} [CommGroup G] {M m : ℕ}
    (hNo : NoSmallOrder G M) (inst : VdfInstance G) (hDis : ¬ isHonestInstance (m + 1) inst)
    (μ : G) :
    (honestFoldSet M m inst μ).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
  by_contra hne
  have hw := halving_lowOrderWitness_of_ne inst μ r₁ r₂ hDis
    (mem_honestFoldSet.mp hr₁) (mem_honestFoldSet.mp hr₂) hne
  exact hw.1 (hNo _ _ hw.2.1 hw.2.2.1 hw.2.2.2)

private theorem noLowOrder_round_avg {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (hNo : NoSmallOrder G M) (step : ℕ → S → PMF (G × (ℕ → S))) {m : ℕ} (inst : VdfInstance G)
    (hDis : ¬ isHonestInstance (m + 1) inst) (p : G × (ℕ → S))
    (ih : ∀ r : Fin M, ¬ isHonestInstance m (foldInstance inst p.1 r.val) →
      (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true).toReal ≤
        (m : ℝ) / M) :
    (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
      (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true)).toReal ≤
      ((m + 1 : ℕ) : ℝ) / M := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  let Sfin := honestFoldSet M m inst p.1
  have hcard : (Sfin.card : ℝ) ≤ 1 := by
    exact_mod_cast noSmallOrder_at_most_one_honest hNo inst hDis p.1
  have hsum : ∑ r : Fin M, (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val)
      true).toReal ≤ 1 + M * ((m : ℝ) / M) := by
    calc ∑ r : Fin M, (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val)
          true).toReal
        ≤ ∑ r : Fin M, if r ∈ Sfin then (1 : ℝ) else (m : ℝ) / M := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hr : r ∈ Sfin
          · simp only [hr, ↓reduceIte]
            exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)
          · simp only [hr, ↓reduceIte]; exact ih r (mt mem_honestFoldSet.mpr hr)
      _ ≤ Sfin.card + M * ((m : ℝ) / M) := by
          calc ∑ r : Fin M, (if r ∈ Sfin then (1 : ℝ) else (m : ℝ) / M)
              ≤ ∑ r : Fin M, ((if r ∈ Sfin then (1 : ℝ) else 0) + (m : ℝ) / M) :=
                Finset.sum_le_sum fun r _ => by
                  split_ifs
                  · exact le_add_of_nonneg_right (by positivity)
                  · rw [zero_add]
            _ = Sfin.card + M * ((m : ℝ) / M) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                simp
      _ ≤ 1 + M * ((m : ℝ) / M) := add_le_add hcard le_rfl
  rw [inv_mul_eq_div, div_le_div_iff₀ hMp hMp]
  calc (∑ r : Fin M, (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val)
          true).toReal) * M ≤ (1 + M * ((m : ℝ) / M)) * M :=
        mul_le_mul_of_nonneg_right hsum hMp.le
    _ = ((m + 1 : ℕ) : ℝ) * M := by field_simp [hMp.ne']; push_cast; ring

private theorem runVdfRounds_succProbability_le_noLowOrder {G S : Type} [CommGroup G]
    (M : ℕ) [NeZero M] (hNo : NoSmallOrder G M) (step : ℕ → S → PMF (G × (ℕ → S))) :
    ∀ (rem : ℕ) (s : S) (inst : VdfInstance G), ¬ isHonestInstance rem inst →
      (runVdfRounds M step rem s inst true).toReal ≤ (rem : ℝ) / (M : ℝ)
  | 0, _, inst, hDis => by
    simp only [runVdfRounds, PMF.pure_apply, isHonestInstance, eval, pow_zero, pow_one] at hDis ⊢
    simp [hDis]
  | m + 1, s, inst, hDis => by
    have hsum_le : ∀ p : G × (ℕ → S),
        (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
          (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true)) ≤ 1 := fun p => by
      rw [tsum_fintype]
      calc ∑ r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
            (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true)
          ≤ ∑ r : Fin M, (PMF.uniformOfFintype (Fin M) r) * 1 :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ true) bot_le
        _ = 1 := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_inv_cancel
              (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M)]
    simp only [runVdfRounds, Bind.bind, PMF.bind_apply]
    rw [ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ((hsum_le p).trans_lt ENNReal.one_lt_top).ne]
    have hstep (p : G × (ℕ → S)) :
        ((step (m + 1) s p) *
          (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
            (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true))).toReal ≤
          (step (m + 1) s p).toReal * (((m + 1 : ℕ) : ℝ) / M) := by
      rw [ENNReal.toReal_mul]
      refine mul_le_mul_of_nonneg_left (noLowOrder_round_avg M hNo step inst hDis p
        (fun r hr => runVdfRounds_succProbability_le_noLowOrder M hNo step m _ _ hr))
        ENNReal.toReal_nonneg
    have hs1 : Summable fun p : G × (ℕ → S) => ((step (m + 1) s p) *
        (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
          (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true))).toReal :=
      Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hstep
        ((PMF.summable_toReal _).mul_right _)
    refine (hs1.tsum_le_tsum hstep ((PMF.summable_toReal _).mul_right _)).trans_eq ?_
    rw [tsum_mul_right, PMF.tsum_toReal, one_mul]

/-- **Exact low-order-free soundness (`Game.SuccWithin`):** in any group family `G` with no
nontrivial `< M n`-order elements, every adaptive `k n`-round prover cheating on `vdfSoundnessGame`
succeeds with probability at most `k n / M n`. -/
theorem vdfProtocol_succWithin_of_noLowOrder (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (hNo : ∀ n, NoSmallOrder (G n) (M n))
    {Resource : Type*} (Within : ℕ → Resource → VdfProver G k → Prop) :
    Game.SuccWithin (vdfSoundnessGame G k M) Within
      (fun n _ => (k n : ℝ≥0) / (M n : ℝ≥0)) := by
  intro n _ prover _
  classical
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  simp only [vdfSoundnessGame, Bind.bind, Pure.pure, PMF.bind_apply, PMF.pure_apply]
  have hne : ∀ x : prover.State n × VdfInstance (G n), ((prover.init n x) * ∑' ok : Bool,
        (runVdfRounds (M n) (prover.step n) (k n) x.1 x.2 ok) *
          if true = (ok && decide (¬ isHonestInstance (k n) x.2)) then 1 else 0) ≠ ⊤ := fun x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
      rw [tsum_bool]
      exact (add_le_add (mul_le_of_le_one_right bot_le (by split_ifs <;> simp))
        (mul_le_of_le_one_right bot_le (by split_ifs <;> simp))).trans_lt (by
          exact ENNReal.add_lt_top.mpr ⟨(PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top,
            (PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top⟩) |>.ne)
  rw [ENNReal.tsum_toReal_eq]
  · have hterm (x : prover.State n × VdfInstance (G n)) :
        ((prover.init n x) * ∑' ok : Bool,
          (runVdfRounds (M n) (prover.step n) (k n) x.1 x.2 ok) *
            if true = (ok && decide (¬ isHonestInstance (k n) x.2)) then 1 else 0).toReal ≤
          (prover.init n x).toReal * ((k n : ℝ) / M n) := by
      rw [ENNReal.toReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [tsum_bool]
      by_cases hH : isHonestInstance (k n) x.2
      · simp only [hH, not_true_eq_false, decide_false, Bool.and_false, Bool.true_eq_false,
          ↓reduceIte, mul_zero, add_zero, ENNReal.toReal_zero]
        positivity
      · simp only [hH, not_false_eq_true, decide_true, Bool.and_true, Bool.true_eq_false,
          ↓reduceIte, mul_zero, mul_one, zero_add]
        exact runVdfRounds_succProbability_le_noLowOrder (M n) (hNo n) (prover.step n)
          (k n) x.1 x.2 hH
    have hs1 : Summable fun x : prover.State n × VdfInstance (G n) =>
        ((prover.init n x) * ∑' ok : Bool,
          (runVdfRounds (M n) (prover.step n) (k n) x.1 x.2 ok) *
            if true = (ok && decide (¬ isHonestInstance (k n) x.2)) then 1 else 0).toReal :=
      Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hterm
        ((PMF.summable_toReal _).mul_right _)
    convert (hs1.tsum_le_tsum hterm ((PMF.summable_toReal _).mul_right _)).trans_eq ?_
    rw [tsum_mul_right, PMF.tsum_toReal, one_mul]
  · intro x; convert hne x

end ExactSoundness

section ComputationalLowOrder

/-- Single-pass `rem`-round fork extractor: at each round, emits `μ` once and draws two
independent challenges `r₁, r₂ : Fin M`. When both fold a dishonest `inst` into honest
sub-instances with `r₁ ≠ r₂`, `halving_lowOrder_of_fork` yields a nontrivial `< M`-order element;
otherwise it continues recursively down `r₁`. -/
@[expose] noncomputable def runVdfForkExtractor {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) : ℕ → S → VdfInstance G → PMF (G × ℕ)
  | 0, _, inst => PMF.pure (inst.x, 0)
  | m + 1, s, inst => do
    let ⟨μ, next⟩ ← step (m + 1) s
    let r₁ ← PMF.uniformOfFintype (Fin M)
    let r₂ ← PMF.uniformOfFintype (Fin M)
    letI := Classical.propDecidable
    if ¬ isHonestInstance (m + 1) inst ∧
        isHonestInstance m (foldInstance inst μ r₁.val) ∧
        isHonestInstance m (foldInstance inst μ r₂.val) ∧ r₁ ≠ r₂ then
      PMF.pure (μ * (eval inst.x (2 ^ m))⁻¹, Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)))
    else
      runVdfForkExtractor M step m (next r₁.val) (foldInstance inst μ r₁.val)

/-- Concrete `k n`-round low-order adversary extracted from an interactive `VdfProver`. -/
@[expose] noncomputable def vdfForkExtractor {G : ℕ → Type} [∀ n, CommGroup (G n)]
    {k M : ℕ → ℕ} [∀ n, NeZero (M n)] (prover : VdfProver G k) :
    VdfLowOrderAdversary G := fun n => do
  let ⟨s, inst⟩ ← prover.init n
  runVdfForkExtractor (M n) (prover.step n) (k n) s inst

private theorem isLowOrderWitness_runVdfFork_step {G : Type} [CommGroup G] {M m : ℕ}
    (inst : VdfInstance G) (μ : G) (r₁ r₂ : Fin M)
    (h : ¬ isHonestInstance (m + 1) inst ∧
      isHonestInstance m (foldInstance inst μ r₁.val) ∧
      isHonestInstance m (foldInstance inst μ r₂.val) ∧ r₁ ≠ r₂) :
    isLowOrderWitness M (μ * (eval inst.x (2 ^ m))⁻¹)
      (Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ))) :=
  halving_lowOrderWitness_of_ne inst μ r₁ r₂ h.1 h.2.1 h.2.2.1 h.2.2.2

private noncomputable def lowOrderMass {G : Type} [CommGroup G] (M : ℕ) (d : PMF (G × ℕ)) :
    ℝ≥0∞ :=
  (d.bind fun q =>
    letI := Classical.propDecidable
    PMF.pure (decide (isLowOrderWitness M q.1 q.2))) true

private theorem lowOrderMass_pure {G : Type} [CommGroup G] (M : ℕ) (q : G × ℕ) :
    lowOrderMass M (PMF.pure q) =
      letI := Classical.propDecidable
      if isLowOrderWitness M q.1 q.2 then 1 else 0 := by
  classical
  simp [lowOrderMass, PMF.pure_bind, PMF.pure_apply]

private theorem lowOrderMass_bind {G : Type} [CommGroup G] (M : ℕ) {α : Type}
    (d : PMF α) (f : α → PMF (G × ℕ)) :
    lowOrderMass M (d.bind f) = ∑' a : α, d a * lowOrderMass M (f a) := by
  simp only [lowOrderMass, PMF.bind_bind, PMF.bind_apply]

private noncomputable def lowOrderProb {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (rem : ℕ) (s : S) (inst : VdfInstance G) : ℝ :=
  (lowOrderMass M (runVdfForkExtractor M step rem s inst)).toReal

private theorem lowOrderProb_bounds {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (rem : ℕ) (s : S) (inst : VdfInstance G) :
    0 ≤ lowOrderProb M step rem s inst ∧ lowOrderProb M step rem s inst ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)).trans_eq ENNReal.toReal_one⟩

private noncomputable def forkPairMass {G : Type} [CommGroup G] (M m : ℕ)
    (inst : VdfInstance G) (μ : G) : ℝ≥0∞ :=
  ∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * ∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ *
    (letI := Classical.propDecidable
     if ¬ isHonestInstance (m + 1) inst ∧ isHonestInstance m (foldInstance inst μ r₁.val) ∧
        isHonestInstance m (foldInstance inst μ r₂.val) ∧ r₁ ≠ r₂ then 1 else 0)

private theorem forkPairMass_eq {G : Type} [CommGroup G] (M m : ℕ) [NeZero M]
    (inst : VdfInstance G) (hDis : ¬ isHonestInstance (m + 1) inst) (μ : G) :
    (forkPairMass M m inst μ).toReal =
      (((honestFoldSet M m inst μ).card *
        ((honestFoldSet M m inst μ).card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2) := by
  let Sfin := honestFoldSet M m inst μ
  have hterm (r₁ r₂ : Fin M) :
      (letI := Classical.propDecidable
       if ¬ isHonestInstance (m + 1) inst ∧ isHonestInstance m (foldInstance inst μ r₁.val) ∧
          isHonestInstance m (foldInstance inst μ r₂.val) ∧ r₁ ≠ r₂ then (1 : ℝ≥0∞) else 0) =
        if r₁ ∈ Sfin ∧ r₂ ∈ Sfin ∧ r₁ ≠ r₂ then 1 else 0 := by
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      exact ⟨mem_honestFoldSet.mpr h1.2.1, mem_honestFoldSet.mpr h1.2.2.1, h1.2.2.2⟩
    · exfalso; apply h1
      exact ⟨hDis, mem_honestFoldSet.mp h2.1, mem_honestFoldSet.mp h2.2.1, h2.2.2⟩
    · rfl
  have hpull : ∀ r₁ : Fin M,
      (∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ *
        if r₁ ∈ Sfin ∧ r₂ ∈ Sfin ∧ r₁ ≠ r₂ then (1 : ℝ≥0∞) else 0) =
        (M : ℝ≥0∞)⁻¹ * (if r₁ ∈ Sfin then ((Sfin.card - 1 : ℕ) : ℝ≥0∞) else 0) := fun r₁ => by
    rw [← Finset.mul_sum]; congr 1
    by_cases h1 : r₁ ∈ Sfin
    · simp only [h1, true_and, ↓reduceIte, Finset.sum_boole]
      have hflt : (Finset.univ.filter fun r₂ : Fin M => r₂ ∈ Sfin ∧ r₁ ≠ r₂) = Sfin.erase r₁ := by
        ext r₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
      rw [hflt, Finset.card_erase_of_mem h1]
    · simp [h1]
  have hsum : (∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * ∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ *
      (if r₁ ∈ Sfin ∧ r₂ ∈ Sfin ∧ r₁ ≠ r₂ then (1 : ℝ≥0∞) else 0)) =
      (((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ≥0∞) / ((M : ℝ≥0∞) ^ 2)) := by
    calc (∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * ∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ *
          if r₁ ∈ Sfin ∧ r₂ ∈ Sfin ∧ r₁ ≠ r₂ then (1 : ℝ≥0∞) else 0)
        = ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) *
            ∑ r₁ : Fin M, (if r₁ ∈ Sfin then ((Sfin.card - 1 : ℕ) : ℝ≥0∞) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [hpull r₁, mul_assoc]
      _ = ((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ≥0∞) / ((M : ℝ≥0∞) ^ 2) := by
          rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero,
            add_zero, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, div_eq_mul_inv, pow_two,
            ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne M)))
              (Or.inl (ENNReal.natCast_ne_top M)), mul_comm]
  rw [forkPairMass]
  have heq : (∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * ∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ *
      (letI := Classical.propDecidable
       if ¬ isHonestInstance (m + 1) inst ∧ isHonestInstance m (foldInstance inst μ r₁.val) ∧
          isHonestInstance m (foldInstance inst μ r₂.val) ∧ r₁ ≠ r₂ then 1 else 0)) =
      (((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ≥0∞) / ((M : ℝ≥0∞) ^ 2)) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun r₁ _ => congrArg _ (Finset.sum_congr rfl fun r₂ _ => ?_)
    exact congrArg _ (hterm r₁ r₂)
  rw [heq, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

private noncomputable def roundExtractMass {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (p : G × (ℕ → S)) : ℝ≥0∞ :=
  forkPairMass M m inst p.1 +
    ∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ *
      if r₁ ∈ honestFoldSet M m inst p.1 then 0 else
        lowOrderMass M (runVdfForkExtractor M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val))

private theorem roundExtractMass_le {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (p : G × (ℕ → S)) :
    roundExtractMass M step m inst p ≤
      ∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * ∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ *
        lowOrderMass M (
          letI := Classical.propDecidable
          if ¬ isHonestInstance (m + 1) inst ∧
              isHonestInstance m (foldInstance inst p.1 r₁.val) ∧
              isHonestInstance m (foldInstance inst p.1 r₂.val) ∧ r₁ ≠ r₂ then
            PMF.pure (p.1 * (eval inst.x (2 ^ m))⁻¹, Int.natAbs ((r₁.val : ℤ) - (r₂.val : ℤ)))
          else
            runVdfForkExtractor M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) := by
  have hMne : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  rw [roundExtractMass, forkPairMass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r₁ _ => ?_
  rw [← mul_add, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ≥0∞) ≤ _)
  by_cases hr₁ : r₁ ∈ honestFoldSet M m inst p.1
  · simp only [hr₁, ↓reduceIte, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r₂ _ => mul_le_mul_of_nonneg_left ?_ bot_le
    split_ifs with h
    · have hw := isLowOrderWitness_runVdfFork_step inst p.1 r₁ r₂ h
      simp [lowOrderMass_pure, hw]
    · exact bot_le
  · have hh1 : ¬ isHonestInstance m (foldInstance inst p.1 r₁.val) := mt mem_honestFoldSet.mpr hr₁
    simp only [hr₁, ↓reduceIte, hh1, false_and, and_false, Finset.sum_const_zero,
      mul_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hMne hMtop, one_mul]

private noncomputable def roundExtractReal {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (p : G × (ℕ → S)) : ℝ :=
  let Sfin := honestFoldSet M m inst p.1
  (((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2)) +
    (∑ r₁ : Fin M, if r₁ ∈ Sfin then 0 else
      lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) / M

private theorem roundExtractReal_eq_toReal {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (hDis : ¬ isHonestInstance (m + 1) inst) (p : G × (ℕ → S)) :
    roundExtractReal M step m inst p = (roundExtractMass M step m inst p).toReal := by
  have hfork_lt : forkPairMass M m inst p.1 ≤ 1 := by
    calc forkPairMass M m inst p.1
        ≤ ∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * ∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ * 1 :=
          Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
              (by split_ifs <;> simp) bot_le) bot_le
      _ = 1 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M)]
  have htail_lt : (∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ *
      if r₁ ∈ honestFoldSet M m inst p.1 then 0 else
        lowOrderMass M (runVdfForkExtractor M step m (p.2 r₁.val)
          (foldInstance inst p.1 r₁.val))) ≤ 1 := by
    calc _ ≤ ∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * 1 :=
          Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
            (by split_ifs <;> [exact bot_le; exact PMF.coe_le_one _ true]) bot_le
      _ = 1 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M)]
  dsimp only [roundExtractReal, roundExtractMass]
  rw [ENNReal.toReal_add (hfork_lt.trans_lt ENNReal.one_lt_top).ne
      (htail_lt.trans_lt ENNReal.one_lt_top).ne,
    forkPairMass_eq M m inst hDis p.1,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (Nat.cast_ne_zero.mpr (NeZero.ne M))) (by
        split_ifs
        · exact ENNReal.zero_ne_top
        · exact PMF.apply_ne_top _ true)]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
  congr 1
  by_cases hr₁ : r₁ ∈ honestFoldSet M m inst p.1 <;> simp [hr₁, lowOrderProb]

private theorem roundExtractReal_bounds {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (inst : VdfInstance G)
    (p : G × (ℕ → S)) :
    0 ≤ roundExtractReal M step m inst p ∧ roundExtractReal M step m inst p ≤ 1 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let Sfin := honestFoldSet M m inst p.1
  refine ⟨add_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun r _ => by
    split_ifs <;> [exact le_rfl; exact (lowOrderProb_bounds M step m _ _).1]) hMr.le), ?_⟩
  have h2 : ∑ r₁ : Fin M, (if r₁ ∈ Sfin then (0 : ℝ) else
      lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) ≤
      ((M - Sfin.card : ℕ) : ℝ) := by
    have hc : ((M - Sfin.card : ℕ) : ℝ) = ∑ _r₁ ∈ Finset.univ \ Sfin, (1 : ℝ) := by
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [hc]
    calc ∑ r₁ : Fin M, (if r₁ ∈ Sfin then (0 : ℝ) else
          lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val))
        ≤ ∑ r₁ : Fin M, if r₁ ∈ Sfin then (0 : ℝ) else 1 := Finset.sum_le_sum fun r₁ _ => by
          split_ifs <;> [exact le_rfl; exact (lowOrderProb_bounds M step m _ _).2]
      _ = ∑ _r₁ ∈ Finset.univ \ Sfin, (1 : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; congr 1; ext r; simp
  have hm_sub : ((M - Sfin.card : ℕ) : ℝ) = M - Sfin.card :=
    Nat.cast_sub (by simpa using Finset.card_le_univ Sfin)
  have hcard_sq : ((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) ≤ (Sfin.card : ℝ) * M := by
    have hle : Sfin.card - 1 ≤ M := (Nat.sub_le _ _).trans (by simpa using Finset.card_le_univ Sfin)
    exact_mod_cast Nat.mul_le_mul_left _ hle
  dsimp only [roundExtractReal]
  have hdiv : ((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2) +
      (∑ r₁ : Fin M, if r₁ ∈ Sfin then 0 else
        lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) / M =
      (((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) + (∑ r₁ : Fin M, if r₁ ∈ Sfin then 0 else
        lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) * M) /
        ((M : ℝ) ^ 2) := by
    field_simp [hMr.ne']
  rw [hdiv, div_le_one (by positivity)]
  calc ((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) + (∑ r₁ : Fin M, if r₁ ∈ Sfin then 0 else
        lowOrderProb M step m (p.2 r₁.val) (foldInstance inst p.1 r₁.val)) * M
      ≤ (Sfin.card : ℝ) * M + ((M - Sfin.card : ℕ) : ℝ) * M :=
        add_le_add hcard_sq (mul_le_mul_of_nonneg_right h2 hMr.le)
    _ = M * M := by rw [hm_sub]; ring
    _ = M ^ 2 := by rw [sq]

private theorem lowOrderProb_step_lower {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (s : S) (inst : VdfInstance G)
    (hDis : ¬ isHonestInstance (m + 1) inst) :
    (∑' p : G × (ℕ → S), (step (m + 1) s p).toReal * roundExtractReal M step m inst p) ≤
      lowOrderProb M step (m + 1) s inst := by
  have hmass : (∑' p : G × (ℕ → S), step (m + 1) s p * roundExtractMass M step m inst p) ≤
      lowOrderMass M (runVdfForkExtractor M step (m + 1) s inst) := by
    rw [runVdfForkExtractor]
    dsimp only [Bind.bind]
    rw [lowOrderMass_bind]
    refine tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le
    simpa only [lowOrderMass_bind, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype]
      using roundExtractMass_le M step m inst p
  have hrhs_ne : ∀ p : G × (ℕ → S),
      step (m + 1) s p * roundExtractMass M step m inst p ≠ ⊤ := fun p =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
      have hfork_le : forkPairMass M m inst p.1 ≤ 1 := by
        calc forkPairMass M m inst p.1 ≤
              ∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * ∑ r₂ : Fin M, (M : ℝ≥0∞)⁻¹ * 1 :=
              Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
                  (by split_ifs <;> simp) bot_le) bot_le
          _ = 1 := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_inv_cancel
              (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M)]
      have htail_le : (∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ *
          if r₁ ∈ honestFoldSet M m inst p.1 then 0 else
            lowOrderMass M (runVdfForkExtractor M step m (p.2 r₁.val)
              (foldInstance inst p.1 r₁.val))) ≤ 1 := by
        calc _ ≤ ∑ r₁ : Fin M, (M : ℝ≥0∞)⁻¹ * 1 := Finset.sum_le_sum fun _ _ =>
              mul_le_mul_of_nonneg_left
                (by split_ifs <;> [exact bot_le; exact PMF.coe_le_one _ true]) bot_le
          _ = 1 := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_inv_cancel
              (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M)]
      exact (add_le_add hfork_le htail_le).trans_lt (by norm_num : (1 : ℝ≥0∞) + 1 < ⊤) |>.ne)
  have hsum_eq : (∑' p : G × (ℕ → S),
        (step (m + 1) s p).toReal * roundExtractReal M step m inst p) =
      (∑' p : G × (ℕ → S), step (m + 1) s p * roundExtractMass M step m inst p).toReal := by
    rw [ENNReal.tsum_toReal_eq hrhs_ne]
    refine tsum_congr fun p => ?_
    rw [ENNReal.toReal_mul, roundExtractReal_eq_toReal M step m inst hDis p]
  exact hsum_eq ▸ ENNReal.toReal_mono (PMF.apply_ne_top _ true) hmass

private theorem round_step_cauchy_schwarz {M m : ℕ} (hM : 0 < M)
    (Sfin : Finset (Fin M)) (a f : Fin M → ℝ)
    (ha1 : ∀ r ∈ Sfin, a r ≤ 1) (hf0 : ∀ r, 0 ≤ f r)
    (ha_ind : ∀ r ∉ Sfin, a r ≤ (m : ℝ) / M + (m : ℝ) * Real.sqrt (f r)) :
    (∑ r : Fin M, a r) / M ≤
      ((m + 1 : ℕ) : ℝ) / M + ((m + 1 : ℕ) : ℝ) * Real.sqrt
        ((((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2)) +
          (∑ r : Fin M, if r ∈ Sfin then 0 else f r) / M) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let f0 : ℝ := ((Sfin.card * (Sfin.card - 1) : ℕ) : ℝ) / ((M : ℝ) ^ 2)
  let g (r : Fin M) : ℝ := if r ∈ Sfin then 0 else f r
  have hg0 : ∀ r, 0 ≤ g r := fun r => by by_cases hr : r ∈ Sfin <;> simp [g, hr, hf0 r]
  have hS : (Sfin.card : ℝ) / M ≤ 1 / M + Real.sqrt f0 := one_div_add_sub_one_le_sum hM Sfin.card
  have hsum : ∑ r : Fin M, a r ≤
      Sfin.card + M * ((m : ℝ) / M) + (m : ℝ) * ∑ r : Fin M, Real.sqrt (g r) := by
    calc ∑ r : Fin M, a r ≤ ∑ r : Fin M,
          (if r ∈ Sfin then (1 : ℝ) else (m : ℝ) / M + (m : ℝ) * Real.sqrt (g r)) :=
        Finset.sum_le_sum fun r _ => by
          by_cases hr : r ∈ Sfin <;> simp [g, hr, ha1, ha_ind]
      _ = (∑ r : Fin M, if r ∈ Sfin then (1 : ℝ) else (m : ℝ) / M) +
            (m : ℝ) * ∑ r : Fin M, Real.sqrt (g r) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : r ∈ Sfin <;> simp [g, hr]
      _ ≤ Sfin.card + M * ((m : ℝ) / M) + (m : ℝ) * ∑ r : Fin M, Real.sqrt (g r) := by
          refine add_le_add ?_ le_rfl
          calc ∑ r : Fin M, (if r ∈ Sfin then (1 : ℝ) else (m : ℝ) / M)
              ≤ ∑ r : Fin M, ((if r ∈ Sfin then (1 : ℝ) else 0) + (m : ℝ) / M) :=
                Finset.sum_le_sum fun r _ => by
                  split_ifs
                  · exact le_add_of_nonneg_right (by positivity)
                  · rw [zero_add]
            _ = Sfin.card + M * ((m : ℝ) / M) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                simp
  have havg := div_le_div_of_nonneg_right hsum hMr.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hMr.ne', mul_div_assoc] at havg
  have hcs := sqrt_finset_avg_le hM g hg0
  have hcomb := one_mul_sqrt_add_mul_sqrt_le m (by positivity : 0 ≤ f0)
    (div_nonneg (Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => hg0 r) hMr.le)
  dsimp only [f0, g] at hS hcs hcomb
  have hm1 : (1 : ℝ) / M + (m : ℝ) / M = ((m + 1 : ℕ) : ℝ) / M := by
    push_cast; rw [add_comm (1 / (M : ℝ)), add_div]
  exact havg.trans (by linarith [mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg m)])

private theorem runVdfRounds_round_expectation_le {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (s : S) (inst : VdfInstance G)
    (ih : ∀ r : S, ∀ i : VdfInstance G, ¬ isHonestInstance m i →
      (runVdfRounds M step m r i true).toReal ≤
        (m : ℝ) / (M : ℝ) + (m : ℝ) * Real.sqrt (lowOrderProb M step m r i)) :
    (∑' p : G × (ℕ → S), ((step (m + 1) s p) * (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
        (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true))).toReal) ≤
      ((m + 1 : ℕ) : ℝ) / (M : ℝ) + ((m + 1 : ℕ) : ℝ) * Real.sqrt
        (∑' p : G × (ℕ → S), (step (m + 1) s p).toReal * roundExtractReal M step m inst p) := by
  have hM := NeZero.pos M
  have hstep (p : G × (ℕ → S)) :
      ((step (m + 1) s p) *
        (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
          (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true))).toReal ≤
        (step (m + 1) s p).toReal * (((m + 1 : ℕ) : ℝ) / M +
          ((m + 1 : ℕ) : ℝ) * Real.sqrt (roundExtractReal M step m inst p)) := by
    rw [ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, inv_mul_eq_div]
    dsimp only [roundExtractReal]
    exact round_step_cauchy_schwarz hM (honestFoldSet M m inst p.1)
      (fun r => (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true).toReal)
      (fun r => lowOrderProb M step m (p.2 r.val) (foldInstance inst p.1 r.val))
      (fun r _ => ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true))
      (fun r => (lowOrderProb_bounds M step m _ _).1)
      (fun r hr => ih _ _ (mt mem_honestFoldSet.mpr hr))
  let C : ℝ := ((m + 1 : ℕ) : ℝ) / M + ((m + 1 : ℕ) : ℝ)
  have hpt (p : G × (ℕ → S)) : (step (m + 1) s p).toReal *
      (((m + 1 : ℕ) : ℝ) / M + ((m + 1 : ℕ) : ℝ) *
        Real.sqrt (roundExtractReal M step m inst p)) ≤ (step (m + 1) s p).toReal * C :=
    mul_le_mul_of_nonneg_left (by
      have := Real.sqrt_le_one.mpr (roundExtractReal_bounds M step m inst p).2
      nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]) ENNReal.toReal_nonneg
  have hs1 : Summable fun p : G × (ℕ → S) => ((step (m + 1) s p) *
      (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
        (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true))).toReal :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun p => (hstep p).trans (hpt p)) ((PMF.summable_toReal _).mul_right C)
  have hs2 : Summable fun p : G × (ℕ → S) => (step (m + 1) s p).toReal *
      (((m + 1 : ℕ) : ℝ) / M + ((m + 1 : ℕ) : ℝ) *
        Real.sqrt (roundExtractReal M step m inst p)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (by positivity))
      hpt ((PMF.summable_toReal _).mul_right C)
  have hcs := real_pmf_expectation_sqrt_le (step (m + 1) s) (roundExtractReal M step m inst)
    (fun p => (roundExtractReal_bounds M step m inst p).1)
    (fun p => (roundExtractReal_bounds M step m inst p).2)
  have hsplit := sum_pmf_add_split (step (m + 1) s) (roundExtractReal M step m inst)
    (fun p => (roundExtractReal_bounds M step m inst p).1)
    (fun p => (roundExtractReal_bounds M step m inst p).2)
    (((m + 1 : ℕ) : ℝ) / M) ((m + 1 : ℕ) : ℝ)
  exact (hs1.tsum_le_tsum hstep hs2).trans
    (hsplit ▸ add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)))

private theorem runVdfRounds_succ_step_le_lowOrder {G S : Type} [CommGroup G] (M : ℕ) [NeZero M]
    (step : ℕ → S → PMF (G × (ℕ → S))) (m : ℕ) (s : S) (inst : VdfInstance G)
    (hDis : ¬ isHonestInstance (m + 1) inst)
    (ih : ∀ r : S, ∀ i : VdfInstance G, ¬ isHonestInstance m i →
      (runVdfRounds M step m r i true).toReal ≤
        (m : ℝ) / (M : ℝ) + (m : ℝ) * Real.sqrt (lowOrderProb M step m r i)) :
    (runVdfRounds M step (m + 1) s inst true).toReal ≤
      ((m + 1 : ℕ) : ℝ) / (M : ℝ) +
        ((m + 1 : ℕ) : ℝ) * Real.sqrt (lowOrderProb M step (m + 1) s inst) := by
  have hsum_le : ∀ p : G × (ℕ → S),
      (∑' r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
        (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true)) ≤ 1 := fun p => by
    rw [tsum_fintype]
    calc ∑ r : Fin M, (PMF.uniformOfFintype (Fin M) r) *
          (runVdfRounds M step m (p.2 r.val) (foldInstance inst p.1 r.val) true)
        ≤ ∑ r : Fin M, (PMF.uniformOfFintype (Fin M) r) * 1 :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ true) bot_le
      _ = 1 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M)]
  simp only [runVdfRounds, Bind.bind, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    ((hsum_le p).trans_lt ENNReal.one_lt_top).ne]
  exact (runVdfRounds_round_expectation_le M step m s inst ih).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (lowOrderProb_step_lower M step m s inst hDis)) (Nat.cast_nonneg _)))

private theorem runVdfRounds_succProbability_le_lowOrder {G S : Type} [CommGroup G]
    (M : ℕ) [NeZero M] (step : ℕ → S → PMF (G × (ℕ → S))) :
    ∀ (rem : ℕ) (s : S) (inst : VdfInstance G), ¬ isHonestInstance rem inst →
      (runVdfRounds M step rem s inst true).toReal ≤
        (rem : ℝ) / (M : ℝ) + (rem : ℝ) * Real.sqrt (lowOrderProb M step rem s inst)
  | 0, _, inst, hDis => by
    simp only [runVdfRounds, PMF.pure_apply, isHonestInstance, eval, pow_zero, pow_one] at hDis ⊢
    simp [hDis]
  | m + 1, s, inst, hDis =>
    runVdfRounds_succ_step_le_lowOrder M step m s inst hDis
      (fun r i hr => runVdfRounds_succProbability_le_lowOrder M step m r i hr)

private theorem vdfLowOrderGame_forkExtractor_eq {G : ℕ → Type} [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (prover : VdfProver G k) (n : ℕ) :
    ((vdfLowOrderGame G M (vdfForkExtractor (M := M) prover) n) true).toReal =
      ∑' x : prover.State n × VdfInstance (G n), (prover.init n x).toReal *
        lowOrderProb (M n) (prover.step n) (k n) x.1 x.2 := by
  have hmass : ∀ x : prover.State n × VdfInstance (G n),
      (∑' a_1 : G n × ℕ,
        runVdfForkExtractor (M n) (prover.step n) (k n) x.1 x.2 a_1 *
          (letI := Classical.propDecidable
           PMF.pure (decide (isLowOrderWitness (M n) a_1.1 a_1.2))) true) =
        lowOrderMass (M n) (runVdfForkExtractor (M n) (prover.step n) (k n) x.1 x.2) :=
    fun x => by simp only [lowOrderMass, PMF.bind_apply]
  simp only [vdfLowOrderGame, vdfForkExtractor, Bind.bind, Pure.pure, PMF.bind_bind,
    PMF.bind_apply, hmass]
  rw [ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun x => by rw [ENNReal.toReal_mul]; rfl
  · intro x
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ true)

private theorem vdfSoundnessGame_le_expectation_lowOrder {G : ℕ → Type} [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)] (prover : VdfProver G k) (n : ℕ) :
    ((vdfSoundnessGame G k M prover n) true).toReal ≤
      (k n : ℝ) / M n + (k n : ℝ) * Real.sqrt
        (∑' x : prover.State n × VdfInstance (G n), (prover.init n x).toReal *
          lowOrderProb (M n) (prover.step n) (k n) x.1 x.2) := by
  classical
  let C : ℝ := (k n : ℝ) / M n + (k n : ℝ)
  have hterm (x : prover.State n × VdfInstance (G n)) :
      ((prover.init n x) * ∑' ok : Bool,
        (runVdfRounds (M n) (prover.step n) (k n) x.1 x.2 ok) *
          if true = (ok && decide (¬ isHonestInstance (k n) x.2)) then 1 else 0).toReal ≤
        (prover.init n x).toReal * ((k n : ℝ) / M n + (k n : ℝ) *
          Real.sqrt (lowOrderProb (M n) (prover.step n) (k n) x.1 x.2)) := by
    rw [ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [tsum_bool]
    by_cases hH : isHonestInstance (k n) x.2
    · simp only [hH, not_true_eq_false, decide_false, Bool.and_false, Bool.true_eq_false,
        ↓reduceIte, mul_zero, add_zero, ENNReal.toReal_zero]
      positivity
    · simp only [hH, not_false_eq_true, decide_true, Bool.and_true, Bool.true_eq_false,
        ↓reduceIte, mul_zero, mul_one, zero_add]
      exact runVdfRounds_succProbability_le_lowOrder (M n) (prover.step n) (k n) x.1 x.2 hH
  have hpt (x : prover.State n × VdfInstance (G n)) :
      (prover.init n x).toReal * ((k n : ℝ) / M n + (k n : ℝ) *
        Real.sqrt (lowOrderProb (M n) (prover.step n) (k n) x.1 x.2)) ≤
        (prover.init n x).toReal * C :=
    mul_le_mul_of_nonneg_left (by
      have := Real.sqrt_le_one.mpr (lowOrderProb_bounds (M n) (prover.step n) (k n) x.1 x.2).2
      nlinarith [Nat.cast_nonneg (α := ℝ) (k n)]) ENNReal.toReal_nonneg
  have hs1 : Summable fun x : prover.State n × VdfInstance (G n) =>
      ((prover.init n x) * ∑' ok : Bool,
        (runVdfRounds (M n) (prover.step n) (k n) x.1 x.2 ok) *
          if true = (ok && decide (¬ isHonestInstance (k n) x.2)) then 1 else 0).toReal :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun x => (hterm x).trans (hpt x)) ((PMF.summable_toReal _).mul_right C)
  have hs2 : Summable fun x : prover.State n × VdfInstance (G n) =>
      (prover.init n x).toReal * ((k n : ℝ) / M n + (k n : ℝ) *
        Real.sqrt (lowOrderProb (M n) (prover.step n) (k n) x.1 x.2)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (by positivity))
      hpt ((PMF.summable_toReal _).mul_right C)
  have hsplit := sum_pmf_add_split (prover.init n)
    (fun x => lowOrderProb (M n) (prover.step n) (k n) x.1 x.2)
    (fun x => (lowOrderProb_bounds (M n) (prover.step n) (k n) x.1 x.2).1)
    (fun x => (lowOrderProb_bounds (M n) (prover.step n) (k n) x.1 x.2).2)
    ((k n : ℝ) / M n) (k n : ℝ)
  have hcs := real_pmf_expectation_sqrt_le (prover.init n)
    (fun x => lowOrderProb (M n) (prover.step n) (k n) x.1 x.2)
    (fun x => (lowOrderProb_bounds (M n) (prover.step n) (k n) x.1 x.2).1)
    (fun x => (lowOrderProb_bounds (M n) (prover.step n) (k n) x.1 x.2).2)
  have hne : ∀ x : prover.State n × VdfInstance (G n), ((prover.init n x) * ∑' ok : Bool,
      (runVdfRounds (M n) (prover.step n) (k n) x.1 x.2 ok) *
        if true = (ok && decide (¬ isHonestInstance (k n) x.2)) then 1 else 0) ≠ ⊤ := fun x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
      rw [tsum_bool]
      exact (add_le_add (mul_le_of_le_one_right bot_le (by split_ifs <;> simp))
        (mul_le_of_le_one_right bot_le (by split_ifs <;> simp))).trans_lt
        (ENNReal.add_lt_top.mpr ⟨(PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top,
          (PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top⟩) |>.ne)
  simp only [vdfSoundnessGame, Bind.bind, Pure.pure, PMF.bind_apply, PMF.pure_apply]
  rw [ENNReal.tsum_toReal_eq]
  · convert (hs1.tsum_le_tsum hterm hs2).trans (hsplit ▸ add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)))
  · intro x; convert hne x

/-- **Step helper for low-order VDF soundness:** conditional algebraic transfer bounding any
`k n`-round cheating prover's success probability by `k n / M n + k n * √(εLO n (lift n r))`,
assuming caller-supplied `WithinLO` preservation `hMap` for `vdfForkExtractor` and concrete
`vdfLowOrderGame` bound `hLO`. This helper does not construct a word-level machine or certify
`WithinLO` preservation for `vdfForkExtractor`. -/
theorem vdfProtocol_succWithin_of_reduction_le (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (k M : ℕ → ℕ) [∀ n, NeZero (M n)]
    {ResP ResLO : Type*}
    (WithinP : ℕ → ResP → VdfProver G k → Prop)
    (WithinLO : ℕ → ResLO → VdfLowOrderAdversary G → Prop)
    (lift : ℕ → ResP → ResLO)
    (hMap : ∀ {n r prover}, WithinP n r prover →
      WithinLO n (lift n r) (vdfForkExtractor (M := M) prover))
    {εLO : ℕ → ResLO → ℝ≥0}
    (hLO : Game.SuccWithin (vdfLowOrderGame G M) WithinLO εLO) :
    Game.SuccWithin (vdfSoundnessGame G k M) WithinP
      (fun n r => (k n : ℝ≥0) / (M n : ℝ≥0) +
        (k n : ℝ≥0) * Real.toNNReal (Real.sqrt (εLO n (lift n r)))) := by
  intro n r prover hP
  have hLO_prob : ((vdfLowOrderGame G M (vdfForkExtractor (M := M) prover) n) true).toReal ≤
      εLO n (lift n r) := by
    simpa only [← NNReal.coe_le_coe, Game.coe_succProbability] using
      hLO n (lift n r) (vdfForkExtractor (M := M) prover) (hMap hP)
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_natCast, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (vdfSoundnessGame_le_expectation_lowOrder k M prover n).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((vdfLowOrderGame_forkExtractor_eq k M prover n) ▸ hLO_prob)) (Nat.cast_nonneg _)))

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
      vdfProtocol_succWithin_of_noLowOrder G k M hNo
        (fun _ (_ : Unit) _ => True) n () prover trivial

/-- Deterministic `1`-round prover attacking `vdfSoundnessGame` with probability `1 / 2` when
`M n = 2` using an element `ω : G n` of order `2` (`ω ≠ 1`, `ω ^ 2 = 1`) and `inst = ⟨1, ω⟩`. -/
@[expose] noncomputable def vdfOrderTwoProver (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (ω : ∀ n, G n) : VdfProver G (fun _ => 1) where
  State := fun _ => Unit
  init := fun n => PMF.pure ((), ⟨1, ω n⟩)
  step := fun n _ _ => PMF.pure (ω n, fun (_ : ℕ) => ())

private theorem succProbability_vdfOrderTwoProver_ge (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (ω : ∀ n, G n) (hNe : ∀ n, ω n ≠ 1) (hSq : ∀ n, ω n ^ 2 = 1) (n : ℕ) :
    (1 : ℝ≥0) / 2 ≤ Game.succProbability (vdfSoundnessGame G (fun _ => 1) (fun _ => 2)
      (vdfOrderTwoProver G ω) n) := by
  classical
  have hdis : ¬ isHonestInstance 1 (⟨1, ω n⟩ : VdfInstance (G n)) := by
    simp [isHonestInstance, eval, hNe n]
  have hge : (2 : ℝ≥0∞)⁻¹ ≤
      (vdfSoundnessGame G (fun _ => 1) (fun _ => 2) (vdfOrderTwoProver G ω) n) true := by
    simp only [vdfSoundnessGame, vdfOrderTwoProver, runVdfRounds, Bind.bind, Pure.pure,
      PMF.bind_apply, PMF.pure_apply]
    rw [tsum_eq_single ((), ⟨1, ω n⟩) (by rintro ⟨u, inst⟩ hne; simp [hne])]
    simp only [↓reduceIte, one_mul, hdis, not_false_eq_true, decide_true, Bool.and_true]
    rw [tsum_bool]
    simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add, mul_one]
    rw [tsum_eq_single (ω n, fun (_ : ℕ) => ()) (by rintro ⟨g, f⟩ hne; simp [hne])]
    simp only [↓reduceIte, one_mul]
    refine le_trans ?_ (le_tsum _ (1 : Fin 2))
    have hok : ((foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) (1 : Fin 2).val).y =
        (foldInstance (⟨1, ω n⟩ : VdfInstance (G n)) (ω n) (1 : Fin 2).val).x ^ 2) := by
      simp only [Fin.val_one, foldInstance, pow_one, one_mul, ← pow_two, hSq n]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, decide_eq_true hok, ↓reduceIte,
      mul_one, Nat.cast_ofNat]
    exact le_rfl
  rw [Game.succProbability, one_div]
  have hnn := ENNReal.toNNReal_mono (PMF.coe_le_one _ true |>.trans_lt ENNReal.one_lt_top |>.ne) hge
  simpa [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] using hnn

/-- **Non-vacuity concrete & asymptotic refutation (`M = 2`):** any group family possessing an
element `ω n` of exact order `2` (`ω ≠ 1`, `ω^2 = 1`) admits a cheating `1`-round prover winning
with probability `≥ 1 / 2` (matching `k / M = 1 / 2` and refuting `ε < 1 / 2` or
`Indistinguishable`). -/
theorem not_vdf_succWithin_orderTwo_half (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (ω : ∀ n, G n) (hNe : ∀ n, ω n ≠ 1) (hSq : ∀ n, ω n ^ 2 = 1) :
    ¬ Game.Indistinguishable (vdfSoundnessGame G (fun _ => 1) (fun _ => 2))
        (fun _ _ => PMF.pure false) (fun _ => True) := by
  intro h
  have hneg := h (vdfOrderTwoProver G ω) trivial
  have hpos : (1 : ℝ≥0) / 2 ≠ 0 := by norm_num
  exact not_negligible_const hpos (negligible_of_le hneg fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_vdfOrderTwoProver_ge G ω hNe hSq n)

end AsymptoticAndNonVacuity

end Cslib.Crypto.Protocols.PietrzakVDF
