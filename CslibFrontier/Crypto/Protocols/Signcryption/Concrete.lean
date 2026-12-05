/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Signcryption
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Concrete forgery, completeness-failure, and two-fork DL bounds for Zheng signcryption

Builds resource-indexed `Game.SuccWithin` security and completeness bounds over
`Cslib.Crypto.Protocols.Signcryption` (`SDSS1` and `SDSS2`):

1. **Unconditional zero-scalar forgery rejection (`sdss1ZeroS_succWithin`,
   `sdss2ZeroSR_succWithin`):**
   Every randomized adversary restricted to `c.s = 0` (`SDSS1`) or `c.s = 0 ∨ c.r = 0` (`SDSS2`)
   succeeds against `unsigncrypt1` / `unsigncrypt2` with exact probability `0`.
2. **Concrete randomized completeness-failure bounds (`≤ 2 * (q n)⁻¹`):**
   Over independent uniform sender secret key `xA` and ephemeral `k` in `ZMod (q n)` (`[Fact
   (q n).Prime]`), `SDSS1` unsigncryption fails with probability at most `2 * (q n)⁻¹`
   (`succWithin_sdss1CompleteFailGame`), and `SDSS2` unsigncryption fails with probability at most
   `2 * (q n)⁻¹` whenever `H (k • (xB • g)) m ≠ 0` (`succWithin_sdss2CompleteFailGame`).
3. **Conditional Discrete-Log -> two-fork extraction reduction step helpers (`#5285`, `#11120`):**
   Using `extractSK1` / `extractSK2` (`sdss1ExtractDLAdversary`, `sdss2ExtractDLAdversary`),
   `(SourceWithin, ε)` discrete-log hardness against the extracted adversary bounds two-fork
   same-key recovery in `sdss1ForkGame` and `sdss2ForkGame` by `ε` when `xB n ≠ 0`
   (`sdss1Fork_succWithin_of_reduction_le`, `sdss2Fork_succWithin_of_reduction_le`).

## Scope

Fixed-group-family concrete games; polynomial-time Turing encodings (`IsPPT`) and full random-oracle
programmability are out of scope (`#5285`, `#11120`).

## Main definitions

* `Cslib.Crypto.Protocols.Signcryption.sdss1ForgeGame`, `sdss2ForgeGame`: keyless forgery games
  against `unsigncrypt1` and `unsigncrypt2`.
* `Cslib.Crypto.Protocols.Signcryption.sdss1CompleteFailGame`, `sdss2CompleteFailGame`: randomized
  completeness-failure experiments over uniform `(xA, k)`.
* `Cslib.Crypto.Protocols.Signcryption.sdssDlGame`, `sdss1ForkGame`, `sdss2ForkGame`,
  `sdss1ExtractDLAdversary`, `sdss2ExtractDLAdversary`: two-fork DL games and extractors.

## Main results

* `Cslib.Crypto.Protocols.Signcryption.sdss1ZeroS_succWithin`, `sdss2ZeroSR_succWithin`:
  unconditional `0`-probability rejection of `c.s = 0` (`SDSS1`/`SDSS2`) and `c.r = 0` (`SDSS2`).
* `Cslib.Crypto.Protocols.Signcryption.succWithin_sdss1CompleteFailGame`,
  `Cslib.Crypto.Protocols.Signcryption.succWithin_sdss2CompleteFailGame`: unconditional `2 * q⁻¹`
  completeness-failure bounds over uniform `(xA, k)`.
* `Cslib.Crypto.Protocols.Signcryption.sdss1Fork_succWithin_of_reduction_le`,
  `Cslib.Crypto.Protocols.Signcryption.sdss2Fork_succWithin_of_reduction_le`: conditional `DL ->`
  two-fork concrete reduction step helpers.
-/

public section

namespace Cslib.Crypto.Protocols.Signcryption

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section SigncryptionConcrete

variable {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
variable {G M : ℕ → Type*} [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  [∀ n, AddCommGroup (M n)]

/-- Forgery experiment testing whether adversary `A` produces a ciphertext accepted by
`unsigncrypt1`. -/
@[expose] noncomputable def sdss1ForgeGame (H : ∀ n, G n → M n → ZMod (q n)) (kdf : ∀ n, G n → M n)
    (g yA : ∀ n, G n) (xB : ∀ n, ZMod (q n))
    (A : ∀ n, PMF (Ciphertext (M n) (q n))) (n : ℕ) : Game :=
  (A n).map fun c => (unsigncrypt1 (H n) (kdf n) (g n) (yA n) (xB n) c).isSome

/-- Forgery experiment testing whether adversary `A` produces a ciphertext accepted by
`unsigncrypt2`. -/
@[expose] noncomputable def sdss2ForgeGame (H : ∀ n, G n → M n → ZMod (q n)) (kdf : ∀ n, G n → M n)
    (g yA : ∀ n, G n) (xB : ∀ n, ZMod (q n))
    (A : ∀ n, PMF (Ciphertext (M n) (q n))) (n : ℕ) : Game :=
  (A n).map fun c => (unsigncrypt2 (H n) (kdf n) (g n) (yA n) (xB n) c).isSome

/-- Any randomized adversary outputting only `c.s = 0` ciphertexts succeeds against
`unsigncrypt1` with probability `0`. -/
theorem sdss1ZeroS_succWithin {Resource : Type*} (H : ∀ n, G n → M n → ZMod (q n))
    (kdf : ∀ n, G n → M n) (g yA : ∀ n, G n) (xB : ∀ n, ZMod (q n))
    (Within : ℕ → Resource → (∀ n, PMF (Ciphertext (M n) (q n))) → Prop)
    (hz : ∀ n r A, Within n r A → ∀ c ∈ (A n).support, c.s = 0) :
    Game.SuccWithin (sdss1ForgeGame H kdf g yA xB) Within (fun _ _ => 0) := by
  intro n r A hw
  classical
  have hzero : (sdss1ForgeGame H kdf g yA xB A n) true = 0 := by
    simp only [sdss1ForgeGame, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun c => ?_
    by_cases hc : c ∈ (A n).support
    · rw [unsigncrypt1_of_s_eq_zero _ _ _ _ _ (hz n r A hw c hc), Option.isSome_none]
      simp
    · have hcz : (A n) c = 0 := not_not.mp ((PMF.mem_support_iff (A n) c).not.mp hc)
      simp [hcz]
  simp [Game.succProbability, hzero]

/-- Any randomized adversary outputting only `c.s = 0 ∨ c.r = 0` ciphertexts succeeds against
`unsigncrypt2` with probability `0`. -/
theorem sdss2ZeroSR_succWithin {Resource : Type*} (H : ∀ n, G n → M n → ZMod (q n))
    (kdf : ∀ n, G n → M n) (g yA : ∀ n, G n) (xB : ∀ n, ZMod (q n))
    (Within : ℕ → Resource → (∀ n, PMF (Ciphertext (M n) (q n))) → Prop)
    (hz : ∀ n r A, Within n r A → ∀ c ∈ (A n).support, c.s = 0 ∨ c.r = 0) :
    Game.SuccWithin (sdss2ForgeGame H kdf g yA xB) Within (fun _ _ => 0) := by
  intro n r A hw
  classical
  have hzero : (sdss2ForgeGame H kdf g yA xB A n) true = 0 := by
    simp only [sdss2ForgeGame, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun c => ?_
    by_cases hc : c ∈ (A n).support
    · rcases hz n r A hw c hc with hs | hr
      · rw [unsigncrypt2_of_s_eq_zero _ _ _ _ _ hs, Option.isSome_none]; simp
      · rw [unsigncrypt2_of_r_eq_zero _ _ _ _ _ hr, Option.isSome_none]; simp
    · have hcz : (A n) c = 0 := not_not.mp ((PMF.mem_support_iff (A n) c).not.mp hc)
      simp [hcz]
  simp [Game.succProbability, hzero]

/-- Randomized `SDSS1` completeness-failure experiment over independent uniform `(xA, k)`. -/
@[expose] noncomputable def sdss1CompleteFailGame [∀ n, DecidableEq (M n)]
    (H : ∀ n, G n → M n → ZMod (q n)) (kdf : ∀ n, G n → M n) (g : ∀ n, G n)
    (xB : ∀ n, ZMod (q n)) (m : ∀ n, M n) (_A : Unit) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun k =>
    (PMF.uniformOfFintype (ZMod (q n))).map fun xA =>
      decide (unsigncrypt1 (H n) (kdf n) (g n) (xA • g n) (xB n)
        (signcrypt1 (H n) (kdf n) (xB n • g n) xA k (m n)) ≠ some (m n))

/-- Randomized `SDSS2` completeness-failure experiment over independent uniform `(xA, k)`. -/
@[expose] noncomputable def sdss2CompleteFailGame [∀ n, DecidableEq (M n)]
    (H : ∀ n, G n → M n → ZMod (q n)) (kdf : ∀ n, G n → M n) (g : ∀ n, G n)
    (xB : ∀ n, ZMod (q n)) (m : ∀ n, M n) (_A : Unit) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun k =>
    (PMF.uniformOfFintype (ZMod (q n))).map fun xA =>
      decide (unsigncrypt2 (H n) (kdf n) (g n) (xA • g n) (xB n)
        (signcrypt2 (H n) (kdf n) (xB n • g n) xA k (m n)) ≠ some (m n))

private theorem uniform_pred_le_two_inv (q : ℕ) [Fact q.Prime] (bad : ZMod q → ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (ZMod q)).map fun xA =>
        decide (k = 0 ∨ xA = bad k)) true ≤ (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ := by
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have hq : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hrow (k : ZMod q) :
      (∑' xA : ZMod q, if true = decide (k = 0 ∨ xA = bad k) then (q : ℝ≥0∞)⁻¹ else 0) ≤
        (if k = 0 then 1 else (q : ℝ≥0∞)⁻¹) := by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, true_or, decide_true]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        ENNReal.mul_inv_cancel hq (ENNReal.natCast_ne_top q)]
    · rw [tsum_eq_single (bad k)]
      · simp [hk]
      · intro xA hx
        simp [hk, hx]
  calc (∑' k : ZMod q, (q : ℝ≥0∞)⁻¹ *
          ∑' xA : ZMod q, if true = decide (k = 0 ∨ xA = bad k) then (q : ℝ≥0∞)⁻¹ else 0)
      ≤ ∑' k : ZMod q, (q : ℝ≥0∞)⁻¹ * (if k = 0 then 1 else (q : ℝ≥0∞)⁻¹) :=
        tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hrow k) zero_le
    _ ≤ ∑' k : ZMod q, ((if k = 0 then (q : ℝ≥0∞)⁻¹ else 0) + (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) :=
        tsum_le_tsum fun k => by
          by_cases hk : k = 0 <;> simp [hk, mul_one]
    _ = (q : ℝ≥0∞)⁻¹ + ∑' _ : ZMod q, (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := by
        rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
          tsum_eq_single (0 : ZMod q) (fun _ h => by simp [h])]
        simp
    _ = (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hq (ENNReal.natCast_ne_top q), one_mul]

/-- Unconditional `2 * (q n)⁻¹` completeness-failure bound for `SDSS1` over uniform `(xA, k)`. -/
theorem succWithin_sdss1CompleteFailGame {Resource : Type*} [∀ n, DecidableEq (M n)]
    (H : ∀ n, G n → M n → ZMod (q n)) (kdf : ∀ n, G n → M n) (g : ∀ n, G n)
    (xB : ∀ n, ZMod (q n)) (m : ∀ n, M n)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (sdss1CompleteFailGame H kdf g xB m) Within
      (fun n _ => (2 : ℝ≥0) * (q n : ℝ≥0)⁻¹) := by
  intro n r _ _
  have hle : (sdss1CompleteFailGame H kdf g xB m () n) true ≤
      ((PMF.uniformOfFintype (ZMod (q n))).bind fun k =>
        (PMF.uniformOfFintype (ZMod (q n))).map fun xA =>
          decide (k = 0 ∨ xA = -(H n (k • (xB n • g n)) (m n)))) true := by
    simp only [sdss1CompleteFailGame, PMF.bind_apply, PMF.map_apply]
    refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (tsum_le_tsum fun xA => ?_) zero_le
    by_cases hc : k = 0 ∨ xA = -(H n (k • (xB n • g n)) (m n))
    · simp [hc]; split_ifs <;> simp
    · push Not at hc
      have hden : H n (k • (xB n • g n)) (m n) + xA ≠ 0 := fun h =>
        hc.2 (eq_neg_of_add_eq_zero_right h)
      have hok := unsigncrypt1_signcrypt1 (H n) (kdf n) (g n) xA (xB n) k (m n) hc.1 hden
      simp [hok]
  have hcast : ((2 * (q n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (q n : ℝ≥0∞)⁻¹ + (q n : ℝ≥0∞)⁻¹ := by
    push_cast; ring
  have h2 := (hle.trans (uniform_pred_le_two_inv (q n)
    fun k => -(H n (k • (xB n • g n)) (m n)))).trans_eq hcast.symm
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top h2).trans_eq (ENNReal.toNNReal_coe _)

/-- Concrete `2 * (q n)⁻¹` completeness-failure bound for `SDSS2` over uniform `(xA, k)` whenever
`H (k • (xB • g)) m ≠ 0`. -/
theorem succWithin_sdss2CompleteFailGame {Resource : Type*} [∀ n, DecidableEq (M n)]
    (H : ∀ n, G n → M n → ZMod (q n)) (kdf : ∀ n, G n → M n) (g : ∀ n, G n)
    (xB : ∀ n, ZMod (q n)) (m : ∀ n, M n)
    (hH : ∀ n (k : ZMod (q n)), H n (k • (xB n • g n)) (m n) ≠ 0)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (sdss2CompleteFailGame H kdf g xB m) Within
      (fun n _ => (2 : ℝ≥0) * (q n : ℝ≥0)⁻¹) := by
  intro n r _ _
  have hle : (sdss2CompleteFailGame H kdf g xB m () n) true ≤
      ((PMF.uniformOfFintype (ZMod (q n))).bind fun k =>
        (PMF.uniformOfFintype (ZMod (q n))).map fun xA =>
          decide (k = 0 ∨ xA = -((H n (k • (xB n • g n)) (m n))⁻¹))) true := by
    simp only [sdss2CompleteFailGame, PMF.bind_apply, PMF.map_apply]
    refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (tsum_le_tsum fun xA => ?_) zero_le
    by_cases hc : k = 0 ∨ xA = -((H n (k • (xB n • g n)) (m n))⁻¹)
    · simp [hc]; split_ifs <;> simp
    · push Not at hc
      have hden : 1 + xA * H n (k • (xB n • g n)) (m n) ≠ 0 := by
        intro h
        apply hc.2
        have h1 : xA * H n (k • (xB n • g n)) (m n) = -1 := eq_neg_of_add_eq_zero_right h
        have hh := congrArg (· * (H n (k • (xB n • g n)) (m n))⁻¹) h1
        rw [mul_assoc, mul_inv_cancel₀ (hH n k), mul_one, neg_mul, one_mul] at hh
        exact hh
      have hok :=
        unsigncrypt2_signcrypt2 (H n) (kdf n) (g n) xA (xB n) k (m n) hc.1 (hH n k) hden
      simp [hok]
  have hcast : ((2 * (q n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (q n : ℝ≥0∞)⁻¹ + (q n : ℝ≥0∞)⁻¹ := by
    push_cast; ring
  have h2 := (hle.trans (uniform_pred_le_two_inv (q n)
    fun k => -((H n (k • (xB n • g n)) (m n))⁻¹))).trans_eq hcast.symm
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top h2).trans_eq (ENNReal.toNNReal_coe _)

variable [∀ n, DecidableEq (G n)]

/-- Discrete-log experiment: recover `x'` with `x' • g = x • g` for uniform `x : ZMod (q n)`. -/
@[expose] noncomputable def sdssDlGame (g : ∀ n, G n)
    (A : ∀ n, G n → PMF (ZMod (q n))) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun x =>
    (A n (x • g n)).map fun x' => decide (x' • g n = x • g n)

/-- `SDSS1` two-fork experiment: produce `(r₁, s₁, r₂, s₂)` with `s₁ ≠ s₂` and equal
`recoverKey1` values. -/
@[expose] noncomputable def sdss1ForkGame (g : ∀ n, G n) (xB : ∀ n, ZMod (q n))
    (A : ∀ n, G n → PMF (ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun x =>
    (A n (x • g n)).map fun ⟨r₁, s₁, r₂, s₂⟩ =>
      decide (recoverKey1 (g n) (x • g n) (xB n) r₁ s₁ =
        recoverKey1 (g n) (x • g n) (xB n) r₂ s₂ ∧ s₁ ≠ s₂)

/-- `SDSS2` two-fork experiment: produce `(r₁, s₁, r₂, s₂)` with `s₁ * r₁ ≠ s₂ * r₂` and equal
`recoverKey2` values. -/
@[expose] noncomputable def sdss2ForkGame (g : ∀ n, G n) (xB : ∀ n, ZMod (q n))
    (A : ∀ n, G n → PMF (ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n))) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun x =>
    (A n (x • g n)).map fun ⟨r₁, s₁, r₂, s₂⟩ =>
      decide (recoverKey2 (g n) (x • g n) (xB n) r₁ s₁ =
        recoverKey2 (g n) (x • g n) (xB n) r₂ s₂ ∧ s₁ * r₁ ≠ s₂ * r₂)

/-- Discrete-log extractor induced by an `SDSS1` two-fork adversary via `extractSK1`. -/
@[expose] noncomputable def sdss1ExtractDLAdversary
    (A : ∀ n, G n → PMF (ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n)))
    (n : ℕ) (yA : G n) : PMF (ZMod (q n)) :=
  (A n yA).map fun ⟨r₁, s₁, r₂, s₂⟩ => extractSK1 r₁ s₁ r₂ s₂

/-- Discrete-log extractor induced by an `SDSS2` two-fork adversary via `extractSK2`. -/
@[expose] noncomputable def sdss2ExtractDLAdversary
    (A : ∀ n, G n → PMF (ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n)))
    (n : ℕ) (yA : G n) : PMF (ZMod (q n)) :=
  (A n yA).map fun ⟨r₁, s₁, r₂, s₂⟩ => extractSK2 r₁ s₁ r₂ s₂

private theorem fork_succWithin_of_extract_eq {Resource : Type*}
    (g : ∀ n, G n)
    (cond : ∀ n, G n → ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n) → Bool)
    (extract : ∀ n, ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n) → ZMod (q n))
    (hextract : ∀ n yA t, cond n yA t = true → extract n t • g n = yA)
    (Within : ℕ → Resource →
      (∀ n, G n → PMF (ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n))) → Prop)
    (DLWithin : ℕ → Resource → (∀ n, G n → PMF (ZMod (q n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hstep : ∀ n r A, Within n r A → DLWithin n r (fun k yA => (A k yA).map (extract k)))
    (hdl : Game.SuccWithin (sdssDlGame g) DLWithin ε) :
    Game.SuccWithin
      (fun A n => (PMF.uniformOfFintype (ZMod (q n))).bind fun x =>
        (A n (x • g n)).map (cond n (x • g n))) Within ε := by
  intro n r A hw
  have hle : ((PMF.uniformOfFintype (ZMod (q n))).bind fun x =>
        (A n (x • g n)).map (cond n (x • g n))) true ≤
      (sdssDlGame g (fun k yA => (A k yA).map (extract k)) n) true := by
    simp only [sdssDlGame, PMF.bind_apply, PMF.map_apply, PMF.map_comp]
    refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (tsum_le_tsum fun t => ?_) zero_le
    by_cases ht : cond n (x • g n) t = true
    · simp [ht, hextract n (x • g n) t ht]
    · simp [ht]
  exact (ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) hle).trans
    (hdl n r (fun k yA => (A k yA).map (extract k)) (hstep n r A hw))

/-- Conditional concrete reduction step helper (`#5285`, `#11120`): if the induced discrete-log
extractor `sdss1ExtractDLAdversary A` succeeds in `sdssDlGame g` within `ε`, then `A` succeeds in
the `SDSS1` two-fork experiment `sdss1ForkGame g xB` within `ε` whenever `xB n ≠ 0`. -/
theorem sdss1Fork_succWithin_of_reduction_le {Resource : Type*}
    (g : ∀ n, G n) (xB : ∀ n, ZMod (q n)) (hxB : ∀ n, xB n ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, G n → PMF (ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n))) → Prop)
    (DLWithin : ℕ → Resource → (∀ n, G n → PMF (ZMod (q n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hstep : ∀ n r A, Within n r A → DLWithin n r (sdss1ExtractDLAdversary A))
    (hdl : Game.SuccWithin (sdssDlGame g) DLWithin ε) :
    Game.SuccWithin (sdss1ForkGame g xB) Within ε :=
  fork_succWithin_of_extract_eq g
    (fun n yA ⟨r₁, s₁, r₂, s₂⟩ =>
      decide (recoverKey1 (g n) yA (xB n) r₁ s₁ =
        recoverKey1 (g n) yA (xB n) r₂ s₂ ∧ s₁ ≠ s₂))
    (fun _ ⟨r₁, s₁, r₂, s₂⟩ => extractSK1 r₁ s₁ r₂ s₂)
    (fun n _ ⟨r₁, s₁, r₂, s₂⟩ h => by
      simp only [decide_eq_true_eq] at h
      exact extractSK1_smul_eq (hxB n) h.2 h.1)
    Within DLWithin ε hstep hdl

/-- Conditional concrete reduction step helper (`#5285`, `#11120`): if the induced discrete-log
extractor `sdss2ExtractDLAdversary A` succeeds in `sdssDlGame g` within `ε`, then `A` succeeds in
the `SDSS2` two-fork experiment `sdss2ForkGame g xB` within `ε` whenever `xB n ≠ 0`. -/
theorem sdss2Fork_succWithin_of_reduction_le {Resource : Type*}
    (g : ∀ n, G n) (xB : ∀ n, ZMod (q n)) (hxB : ∀ n, xB n ≠ 0)
    (Within : ℕ → Resource →
      (∀ n, G n → PMF (ZMod (q n) × ZMod (q n) × ZMod (q n) × ZMod (q n))) → Prop)
    (DLWithin : ℕ → Resource → (∀ n, G n → PMF (ZMod (q n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hstep : ∀ n r A, Within n r A → DLWithin n r (sdss2ExtractDLAdversary A))
    (hdl : Game.SuccWithin (sdssDlGame g) DLWithin ε) :
    Game.SuccWithin (sdss2ForkGame g xB) Within ε :=
  fork_succWithin_of_extract_eq g
    (fun n yA ⟨r₁, s₁, r₂, s₂⟩ =>
      decide (recoverKey2 (g n) yA (xB n) r₁ s₁ =
        recoverKey2 (g n) yA (xB n) r₂ s₂ ∧ s₁ * r₁ ≠ s₂ * r₂))
    (fun _ ⟨r₁, s₁, r₂, s₂⟩ => extractSK2 r₁ s₁ r₂ s₂)
    (fun n _ ⟨r₁, s₁, r₂, s₂⟩ h => by
      simp only [decide_eq_true_eq] at h
      exact extractSK2_smul_eq (hxB n) h.2 h.1)
    Within DLWithin ε hstep hdl

end SigncryptionConcrete

end Cslib.Crypto.Protocols.Signcryption
