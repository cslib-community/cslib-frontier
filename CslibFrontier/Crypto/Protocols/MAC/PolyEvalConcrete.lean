/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Concrete
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Crypto.Protocols.MAC.OneTime
public import CslibFrontier.Crypto.Protocols.MAC.PolynomialEvaluation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `Game.SuccWithin` Security for One-Time, Polynomial-Evaluation, and GHASH MACs

This module lifts the one-time PUF MAC theorems (`CslibFrontier/Crypto/Protocols/MAC/OneTime.lean`,
[BonehShoup2023], Lemma 7.11 and Theorem 7.12), polynomial-evaluation hashes
(`CslibFrontier/Crypto/Protocols/MAC/PolynomialEvaluation.lean`, [KatzLindell2020], Theorem 4.17
and Exercise 4.22), and GHASH / GCM (`CslibFrontier/Crypto/Protocols/MAC/GHASH.lean`,
[BonehShoup2023], Section 9.7) into concrete `Game.SuccWithin` security theorems, explicit
non-vacuity refutations, and growing-family asymptotic recoveries:

1. **One-time PUF / DUF MACs (`Game.SuccWithin`)**:
   * `succWithin_oneTimeForgeExperiment_of_puf`: two-stage one-time MAC security (`≤ ε n`) from
     `UHF.IsPairwiseUnpredictable`.
   * `succWithin_forgeExperiment_hash_freshPair_of_puf`: adaptive strong fresh-pair one-time MAC
     security (`≤ ε n`) in `forgeExperiment` over nontrivial message families.
   * `succWithin_forgeExperiment_add_uniform_of_duf`: combined Boneh–Shoup Lemma 7.11 + Theorem
     7.12 (`IsDeltaUniversalHash` + uniform pad mask → `Game.SuccWithin` in `forgeExperiment`).
2. **Polynomial-evaluation MACs (`Game.SuccWithin`, [KatzLindell2020], Theorem 4.17 & Ex. 4.22)**:
   * `succWithin_oneTime_polyEvalHash`, `succWithin_counterStrong_polyEvalHash`,
     `succWithin_nonceStrong_polyEvalHash`, `succWithin_randomNonceStrong_polyEvalHash`:
     `ℓ n / |F n|` (and `+ Q.choose 2 / |N n|` for randomized nonces) for
     `PolynomialEvaluation.hash`.
   * `succWithin_oneTime_fixedTopHash` and `succWithin_oneTime_ascendingHash`: `ℓ n / |F n|`
     concrete security for Exercise 4.22(a) and 4.22(c) when positive lengths avoid `0`.
   * Concrete non-vacuity refutations (`¬ Game.SuccWithin` for every bound `< 1`):
     * `not_succWithin_oneTime_constantTermHash` (Exercise 4.22(b): constant difference
       `e 0 - e 1` between `[]` and `[0]`).
     * `not_succWithin_oneTime_fixedTopHash_zeroLen` (Exercise 4.22(a) with `e 1 = 0`).
     * `not_succWithin_oneTime_ascendingHash_zeroLen` (Exercise 4.22(c) with `e 1 = 0`).
3. **GHASH and GCM-input Carter–Wegman MACs (`Game.SuccWithin`, [BonehShoup2023], §9.7)**:
   * `succWithin_oneTime_ghash`, `succWithin_nonceStrong_ghash`,
     `succWithin_randomNonceStrong_ghash`: `ℓ n / |F n|` over any field family `F n` with a
     length-determining injective block encoding.
   * `succWithin_oneTime_ghashBits`, `succWithin_nonceStrong_ghashBits`,
     `succWithin_randomNonceStrong_ghashBits`: `ℓ n / 2 ^ (w n)` on `w n`-bit blocks through
     additive encodings `e n : F n ≃+ BitString (w n)`.
   * `succWithin_oneTime_ghashBits_gcmHashInput`, `succWithin_nonceStrong_ghashBits_gcmHashInput`,
     `succWithin_randomNonceStrong_ghashBits_gcmHashInput`: GCM line (∗) (`d' ‖ c' ‖ len(d) ‖
     len(c)` with `< 2 ^ 64` bit lengths and `≤ ℓ` blocks) gives exact `ℓ / 2 ^ 128` (and
     `Q.choose 2 / |N| + max (ℓ / 2 ^ 128) (1 / 2 ^ 128)` for randomized nonces).
   * `not_succWithin_oneTime_ghash_raw`: without length-determining encoding, raw GHASH collides
     on `[]` and `[0]` under every key, refuting any `Game.SuccWithin` bound `< 1`.
4. **Growing-family asymptotic recoveries**:
   * `indistinguishable_nonceStrong_ghashBits_of_negligible` and
     `indistinguishable_randomNonceStrong_polyEvalHash_of_negligible`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 4.5.2 (Theorem 4.17) and Exercise 4.22.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 7.6 (Lemma 7.11, Theorem 7.12) and Section 9.7 (GHASH / GCM).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Crypto.Protocols.CarterWegman
open scoped NNReal ENNReal

/-! ### Section 1: Concrete `Game.SuccWithin` One-Time PUF and Masked-DUF MACs -/

section OneTimeConcrete

private theorem isDeltaUniversalHash_coe_div {K M Y : Type} [Fintype K] [Nonempty K] [AddGroup Y]
    {hash : K → M → Y} {ℓ : ℕ}
    (h : IsDeltaUniversalHash (PMF.uniformOfFintype K) hash
      ((ℓ : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞))) :
    IsDeltaUniversalHash (PMF.uniformOfFintype K) hash
      (((ℓ : ℝ≥0) / (Fintype.card K : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := K))),
    ENNReal.coe_natCast] using h

/-- **Concrete two-stage one-time MAC security (`Game.SuccWithin`)** ([BonehShoup2023], Theorem
7.12): for any growing family of `ε n`-pairwise-unpredictable hashes `H n`, every two-stage
forger succeeds in `oneTimeForgeExperiment` with probability at most `ε n`. -/
theorem succWithin_oneTimeForgeExperiment_of_puf {K M T σ : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (T n)]
    (H : ∀ n, K n → M n → T n) {ε : ℕ → ℝ≥0}
    (h : ∀ n, UHF.IsPairwiseUnpredictable (H n) (ε n)) :
    Game.SuccWithin
      (fun (A : ∀ k, TwoStage Unit (M k) (T k) (M k × T k) (σ k)) n =>
        ProbComp.eval (oneTimeForgeExperiment (ProbComp.uniform (K n))
          (fun k m => pure (H n k m)) (fun k m t => decide (H n k m = t))
          ((A n).choose ()) (A n).guess))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) :=
  fun n _ A _ => succProbability_le_of_apply_true_le (oneTimeForgeExperiment_hash_le (h n) (A n))

/-- **Concrete strong fresh-pair one-time MAC security (`Game.SuccWithin`)** in `forgeExperiment`
([BonehShoup2023], Theorem 7.12): over nontrivial growing message spaces `M n`, every adaptive
oracle adversary (including 0-query adversaries) succeeds with probability at most `ε n`. -/
theorem succWithin_forgeExperiment_hash_freshPair_of_puf {K M T : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, Nontrivial (M n)]
    [∀ n, DecidableEq (T n)] [∀ n, Inhabited (T n)]
    (H : ∀ n, K n → M n → T n) {ε : ℕ → ℝ≥0}
    (h : ∀ n, UHF.IsPairwiseUnpredictable (H n) (ε n)) :
    Game.SuccWithin
      (fun (A : ∀ k, Unit → ProbOracleComp (fun _ : M k => T k) (M k × T k)) n =>
        ProbComp.eval (forgeExperiment (((), ·) <$> ProbComp.uniform (K n))
          (Signer.ofSign (fun k m => pure (H n k m))).oneTime
          (fun _ k m t => decide (H n k m = t)) freshPair (A n)))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) :=
  fun n _ A _ => succProbability_le_of_apply_true_le (forgeExperiment_hash_freshPair_le (h n) (A n))

/-- **Concrete masked-DUF one-time MAC security (`Game.SuccWithin`)** ([BonehShoup2023], Lemma 7.11
+ Theorem 7.12): masking an `ε n`-DUF `H n` with an independent uniform pad in `Y n` yields a
strong fresh-pair one-time MAC with `Game.SuccWithin` bound `ε n`. -/
theorem succWithin_forgeExperiment_add_uniform_of_duf {K M Y : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, DecidableEq (M n)] [∀ n, Nontrivial (M n)]
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Inhabited (Y n)]
    (H : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (h : ∀ n, IsDeltaUniversalHash (PMF.uniformOfFintype (K n)) (H n) (ε n)) :
    Game.SuccWithin
      (fun (A : ∀ k, Unit → ProbOracleComp (fun _ : M k => Y k) (M k × Y k)) n =>
        ProbComp.eval (forgeExperiment (((), ·) <$> ProbComp.uniform (K n × Y n))
          (Signer.ofSign (fun (key : K n × Y n) m => pure (H n key.1 m + key.2))).oneTime
          (fun _ (key : K n × Y n) m t => decide (H n key.1 m + key.2 = t)) freshPair (A n)))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) :=
  succWithin_forgeExperiment_hash_freshPair_of_puf
    (fun n (key : K n × Y n) m => H n key.1 m + key.2)
    (fun n => UHF.isPairwiseUnpredictable_add_uniform (h n))

end OneTimeConcrete

/-! ### Section 2: Concrete `Game.SuccWithin` Security for Polynomial-Evaluation MACs -/

section PolyEvalConcrete

open PolynomialEvaluation

variable {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]

/-- **Concrete one-time Carter–Wegman security for `PolynomialEvaluation.hash`**
([KatzLindell2020], Theorem 4.17): `ℓ n / |F n|` for any injective length encoding. -/
theorem succWithin_oneTime_polyEvalHash (ℓ : ℕ → ℕ)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hencode : ∀ n, Function.Injective (encodeLength n)) :
    Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) n =>
        oneTimeGame (PMF.uniformOfFintype (F n)) (PolynomialEvaluation.hash (encodeLength n))
          (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :=
  succWithin_oneTimeGame (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))

/-- **Concrete issued-counter strong Carter–Wegman security for `PolynomialEvaluation.hash`**
([KatzLindell2020], Theorem 4.17): `ℓ n / |F n|` with zero query degradation. -/
theorem succWithin_counterStrong_polyEvalHash (ℓ : ℕ → ℕ)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hencode : ∀ n, Function.Injective (encodeLength n)) :
    Game.SuccWithin
      (fun (A : ∀ k, CounterForger (Message (F k) (ℓ k)) (F k)) n =>
        counterStrongGame (PMF.uniformOfFintype (F n))
          (PolynomialEvaluation.hash (encodeLength n)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :=
  succWithin_counterStrongGame (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))

/-- **Concrete nonce-based SUF-CMA security for `PolynomialEvaluation.hash`**:
`max (ℓ n / |F n|) (1 / |F n|)` (equal to `ℓ n / |F n|` whenever `1 ≤ ℓ n`). -/
theorem succWithin_nonceStrong_polyEvalHash {N : ℕ → Type}
    [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    (ℓ : ℕ → ℕ) (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hencode : ∀ n, Function.Injective (encodeLength n)) :
    Game.SuccWithin
      (fun (A : ∀ k, NonceForger (Message (F k) (ℓ k)) (N k) (F k)) n =>
        nonceStrongGame (PMF.uniformOfFintype (F n))
          (PolynomialEvaluation.hash (encodeLength n)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => max ((ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
        (Fintype.card (F n) : ℝ≥0)⁻¹) :=
  succWithin_nonceStrongGame (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))

/-- **Sharp concrete randomized-nonce SUF-CMA security for `PolynomialEvaluation.hash`**:
`Q.choose 2 / |N n| + max (ℓ n / |F n|) (1 / |F n|)`. -/
theorem succWithin_randomNonceStrong_polyEvalHash {N : ℕ → Type}
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (ℓ : ℕ → ℕ) (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hencode : ∀ n, Function.Injective (encodeLength n)) :
    Game.SuccWithin
      (fun (A : ∀ k, RandomNonceForger (Message (F k) (ℓ k)) (N k) (F k)) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (F n))
          (PolynomialEvaluation.hash (encodeLength n)) (A n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceSharpBound (Fintype.card (N n)) (Fintype.card (F n))
        ((ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) Q) :=
  succWithin_randomNonceStrongGame_sharp (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))

/-- **Growing-family asymptotic recovery for randomized-nonce `PolynomialEvaluation.hash`**: when
`ℓ` is polynomially bounded and both `1 / |F n|` and `1 / |N n|` are negligible, every
polynomially query-bounded `RandomNonceForger` family has negligible SUF-CMA forgery probability. -/
theorem indistinguishable_randomNonceStrong_polyEvalHash_of_negligible {N : ℕ → Type}
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ)
    (encodeLength : ∀ n, Fin (ℓ n) → F n) (hencode : ∀ n, Function.Injective (encodeLength n))
    (hN : Negligible fun n => (Fintype.card (N n) : ℝ≥0)⁻¹)
    (hF : Negligible fun n => (Fintype.card (F n) : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun (A : ∀ k, RandomNonceForger (Message (F k) (ℓ k)) (N k) (F k)) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (F n))
          (PolynomialEvaluation.hash (encodeLength n)) (A n))
      (fun _ _ => PMF.pure false)
      (fun A => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, WithinRandomNonceQueries n (Q n) A) :=
  indistinguishable_randomNonceStrongGame_of_negligible
    (fun n => PMF.uniformOfFintype (F n))
    (fun n => PolynomialEvaluation.hash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_hash (hencode n)))
    hN hF (by simpa [div_eq_mul_inv] using hF.polynomiallyBounded_mul hℓ)

/-- **Concrete one-time security for `fixedTopHash`** ([KatzLindell2020], Exercise 4.22(a),
positive part): `ℓ n / |F n|` whenever positive lengths never encode to `0`. -/
theorem succWithin_oneTime_fixedTopHash (ℓ : ℕ → ℕ)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hpos : ∀ n (d : Fin (ℓ n)), d.val ≠ 0 → encodeLength n d ≠ 0) :
    Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) n =>
        oneTimeGame (PMF.uniformOfFintype (F n)) (fixedTopHash (encodeLength n)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :=
  succWithin_oneTimeGame (fun n => PMF.uniformOfFintype (F n))
    (fun n => fixedTopHash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_fixedTopHash (hpos n)))

/-- **Concrete one-time security for `ascendingHash`** ([KatzLindell2020], Exercise 4.22(c),
positive part): `ℓ n / |F n|` whenever positive lengths never encode to `0`. -/
theorem succWithin_oneTime_ascendingHash (ℓ : ℕ → ℕ)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    (hpos : ∀ n (d : Fin (ℓ n)), d.val ≠ 0 → encodeLength n d ≠ 0) :
    Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) n =>
        oneTimeGame (PMF.uniformOfFintype (F n)) (ascendingHash (encodeLength n)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :=
  succWithin_oneTimeGame (fun n => PMF.uniformOfFintype (F n))
    (fun n => ascendingHash (encodeLength n))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_ascendingHash (hpos n)))

/-- **Concrete non-vacuity refutation for `constantTermHash`** ([KatzLindell2020], Exercise
4.22(b)): for `1 < ℓ n` and any length encoding, querying `[]` and forging `[0]` with tag shift
`encodeLength n 1 - encodeLength n 0` succeeds with probability `1`, refuting any bound `< 1`. -/
theorem not_succWithin_oneTime_constantTermHash (ℓ : ℕ → ℕ) (hℓpos : ∀ k, 0 < ℓ k)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    {n : ℕ} (h1 : 1 < ℓ n) {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k)) (constantTermHash (encodeLength k)) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  have (k : ℕ) : Nonempty (Message (F k) (ℓ k)) := ⟨⟨[], by simpa using hℓpos k⟩⟩
  let m₀ : Message (F n) (ℓ n) := ⟨[], by simp; omega⟩
  let m₁ : Message (F n) (ℓ n) := ⟨[0], by simpa using h1⟩
  refine not_succWithin_oneTimeGame_of_constDiff (fun k => PMF.uniformOfFintype (F k))
    (fun k => constantTermHash (encodeLength k)) m₀ m₁ (by simp [m₀, m₁])
    (encodeLength n ⟨1, h1⟩ - encodeLength n ⟨0, by omega⟩) (fun k => ?_) hlt
  simp [constantTermHash, coefficients, m₀, m₁]

/-- **Concrete non-vacuity refutation for `fixedTopHash` when `encodeLength n 1 = 0`**
([KatzLindell2020], Exercise 4.22(a), negative part): `[]` and `[encodeLength n 0]` collide under
every key, so `oneTimeDiffForger` wins `oneTimeGame` with probability `1`. -/
theorem not_succWithin_oneTime_fixedTopHash_zeroLen (ℓ : ℕ → ℕ) (hℓpos : ∀ k, 0 < ℓ k)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    {n : ℕ} (h1 : 1 < ℓ n) (hzero : encodeLength n ⟨1, h1⟩ = 0)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k)) (fixedTopHash (encodeLength k)) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  have (k : ℕ) : Nonempty (Message (F k) (ℓ k)) := ⟨⟨[], by simpa using hℓpos k⟩⟩
  let m₀ : Message (F n) (ℓ n) := ⟨[], by simp; omega⟩
  let m₁ : Message (F n) (ℓ n) := ⟨[encodeLength n ⟨0, by omega⟩], by simpa using h1⟩
  refine not_succWithin_oneTimeGame_of_constDiff (fun k => PMF.uniformOfFintype (F k))
    (fun k => fixedTopHash (encodeLength k)) m₀ m₁ (by simp [m₀, m₁]) 0 (fun k => ?_) hlt
  have hpow : k ^ (ℓ n - 1) = k ^ (ℓ n - 2) * k := by
    rw [← pow_succ]; congr 1; omega
  simp [fixedTopHash, PolynomialEvaluation.hash, coefficients, ascendingEval, m₀, m₁, hzero, hpow]
  ring

/-- **Concrete non-vacuity refutation for `ascendingHash` when `encodeLength n 1 = 0`**
([KatzLindell2020], Exercise 4.22(c), negative part): `[]` and `[encodeLength n 0]` collide under
every key, refuting any bound `< 1`. -/
theorem not_succWithin_oneTime_ascendingHash_zeroLen (ℓ : ℕ → ℕ) (hℓpos : ∀ k, 0 < ℓ k)
    (encodeLength : ∀ n, Fin (ℓ n) → F n)
    {n : ℕ} (h1 : 1 < ℓ n) (hzero : encodeLength n ⟨1, h1⟩ = 0)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (Message (F k) (ℓ k)) (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k)) (ascendingHash (encodeLength k)) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  have (k : ℕ) : Nonempty (Message (F k) (ℓ k)) := ⟨⟨[], by simpa using hℓpos k⟩⟩
  let m₀ : Message (F n) (ℓ n) := ⟨[], by simp; omega⟩
  let m₁ : Message (F n) (ℓ n) := ⟨[encodeLength n ⟨0, by omega⟩], by simpa using h1⟩
  refine not_succWithin_oneTimeGame_of_constDiff (fun k => PMF.uniformOfFintype (F k))
    (fun k => ascendingHash (encodeLength k)) m₀ m₁ (by simp [m₀, m₁]) 0 (fun k => ?_) hlt
  simp [ascendingHash, coefficients, ascendingEval, m₀, m₁, hzero]

end PolyEvalConcrete

/-! ### Section 4: Concrete `Game.SuccWithin` Security for GHASH and GCM-Input MACs -/

section GHASHConcrete

/-- **Concrete one-time Carter–Wegman security for `ghash`** over any field family `F n` with a
length-determining injective block encoding of at most `ℓ n` blocks: `ℓ n / |F n|`. -/
theorem succWithin_oneTime_ghash {F X : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)] [∀ n, DecidableEq (X n)]
    (ℓ : ℕ → ℕ) (enc : ∀ n, X n → List (F n))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (X k) (F k)) n =>
        oneTimeGame (PMF.uniformOfFintype (F n)) (fun k x => ghash k (enc n x)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) :=
  succWithin_oneTimeGame (fun n => PMF.uniformOfFintype (F n))
    (fun n k x => ghash k (enc n x))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_ghash (enc n) (hinj n) (hlast n) (hlen n)))

/-- **Concrete nonce-based SUF-CMA security for `ghash`**: `max (ℓ n / |F n|) (1 / |F n|)`. -/
theorem succWithin_nonceStrong_ghash {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, DecidableEq (X n)] [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    (ℓ : ℕ → ℕ) (enc : ∀ n, X n → List (F n))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, NonceForger (X k) (N k) (F k)) n =>
        nonceStrongGame (PMF.uniformOfFintype (F n)) (fun k x => ghash k (enc n x)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => max ((ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
        (Fintype.card (F n) : ℝ≥0)⁻¹) :=
  succWithin_nonceStrongGame (fun n => PMF.uniformOfFintype (F n))
    (fun n k x => ghash k (enc n x))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_ghash (enc n) (hinj n) (hlast n) (hlen n)))

/-- **Sharp concrete randomized-nonce SUF-CMA security for `ghash`**:
`Q.choose 2 / |N n| + max (ℓ n / |F n|) (1 / |F n|)`. -/
theorem succWithin_randomNonceStrong_ghash {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    [∀ n, DecidableEq (X n)] [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (ℓ : ℕ → ℕ) (enc : ∀ n, X n → List (F n))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, RandomNonceForger (X k) (N k) (F k)) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (F n)) (fun k x => ghash k (enc n x)) (A n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceSharpBound (Fintype.card (N n)) (Fintype.card (F n))
        ((ℓ n : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) Q) :=
  succWithin_randomNonceStrongGame_sharp (fun n => PMF.uniformOfFintype (F n))
    (fun n k x => ghash k (enc n x))
    (fun n => isDeltaUniversalHash_coe_div
      (isDeltaUniversalHash_ghash (enc n) (hinj n) (hlast n) (hlen n)))

/-- **Concrete non-vacuity refutation for unpadded raw `ghash`** ([BonehShoup2023], §9.7):
without a length block, `[]` and `[0]` collide under every key (`ghash_cons_zero`), so
`oneTimeDiffForger` wins `oneTimeGame` with probability `1` whenever `1 ≤ ℓ n`, refuting any
bound `< 1`. -/
theorem not_succWithin_oneTime_ghash_raw {F : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (ℓ : ℕ → ℕ) {n : ℕ} (hℓ : 1 ≤ ℓ n) {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger {z : List (F k) // z.length ≤ ℓ k} (F k)) k =>
        oneTimeGame (PMF.uniformOfFintype (F k))
          (fun key (z : {z : List (F k) // z.length ≤ ℓ k}) => ghash key z.val) (A k))
      (fun _ (_ : Unit) _ => True) ε := by
  have (k : ℕ) : Nonempty {z : List (F k) // z.length ≤ ℓ k} := ⟨⟨[], Nat.zero_le _⟩⟩
  let m₀ : {z : List (F n) // z.length ≤ ℓ n} := ⟨[], Nat.zero_le _⟩
  let m₁ : {z : List (F n) // z.length ≤ ℓ n} := ⟨[0], hℓ⟩
  refine not_succWithin_oneTimeGame_of_constDiff (fun k => PMF.uniformOfFintype (F k))
    (fun k key (z : {z : List (F k) // z.length ≤ ℓ k}) => ghash key z.val)
    m₀ m₁ (by simp [m₀, m₁]) 0 (fun key => ?_) hlt
  simp [m₀, m₁, ghash_cons_zero]

private theorem isDeltaUniversalHash_ghashBits_nnreal {F X : Type} [Field F] {w ℓ : ℕ}
    (e : F ≃+ BitString w) (enc : X → List (BitString w)) (hinj : Function.Injective enc)
    (hlast : ∀ x x', (enc x).getLastD 0 = (enc x').getLastD 0 → (enc x).length = (enc x').length)
    (hlen : ∀ x, (enc x).length ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString w))
      (fun k x => ghashBits e k (enc x)) (((ℓ : ℝ≥0) / (2 : ℝ≥0) ^ w : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using isDeltaUniversalHash_ghashBits e enc hinj hlast hlen

/-- **Concrete one-time Carter–Wegman security for `ghashBits`**: `ℓ n / 2 ^ (w n)` on `w n`-bit
blocks through additive encodings `e n : F n ≃+ BitString (w n)`. -/
theorem succWithin_oneTime_ghashBits {F X : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, DecidableEq (X n)]
    (w ℓ : ℕ → ℕ) (e : ∀ n, F n ≃+ BitString (w n))
    (enc : ∀ n, X n → List (BitString (w n)))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, OneTimeForger (X k) (BitString (w k))) n =>
        oneTimeGame (PMF.uniformOfFintype (BitString (w n)))
          (fun k x => ghashBits (e n) k (enc n x)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (ℓ n : ℝ≥0) / (2 : ℝ≥0) ^ (w n)) :=
  succWithin_oneTimeGame (fun n => PMF.uniformOfFintype (BitString (w n)))
    (fun n k x => ghashBits (e n) k (enc n x))
    (fun n => isDeltaUniversalHash_ghashBits_nnreal (e n) (enc n) (hinj n) (hlast n) (hlen n))

/-- **Concrete nonce-based SUF-CMA security for `ghashBits`**:
`max (ℓ n / 2 ^ (w n)) (2 ^ (w n))⁻¹`. -/
theorem succWithin_nonceStrong_ghashBits {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    (w ℓ : ℕ → ℕ) (e : ∀ n, F n ≃+ BitString (w n))
    (enc : ∀ n, X n → List (BitString (w n)))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, NonceForger (X k) (N k) (BitString (w k))) n =>
        nonceStrongGame (PMF.uniformOfFintype (BitString (w n)))
          (fun k x => ghashBits (e n) k (enc n x)) (A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => max ((ℓ n : ℝ≥0) / (2 : ℝ≥0) ^ (w n)) ((2 : ℝ≥0) ^ (w n))⁻¹) := by
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    succWithin_nonceStrongGame (fun n => PMF.uniformOfFintype (BitString (w n)))
      (fun n k x => ghashBits (e n) k (enc n x))
      (fun n => isDeltaUniversalHash_ghashBits_nnreal (e n) (enc n) (hinj n) (hlast n) (hlen n))

/-- **Sharp concrete randomized-nonce SUF-CMA security for `ghashBits`**:
`Q.choose 2 / |N n| + max (ℓ n / 2 ^ (w n)) (2 ^ (w n))⁻¹`. -/
theorem succWithin_randomNonceStrong_ghashBits {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]
    (w ℓ : ℕ → ℕ) (e : ∀ n, F n ≃+ BitString (w n))
    (enc : ∀ n, X n → List (BitString (w n)))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.SuccWithin
      (fun (A : ∀ k, RandomNonceForger (X k) (N k) (BitString (w k))) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (BitString (w n)))
          (fun k x => ghashBits (e n) k (enc n x)) (A n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceSharpBound (Fintype.card (N n)) (2 ^ (w n))
        ((ℓ n : ℝ≥0) / (2 : ℝ≥0) ^ (w n)) Q) := by
  simpa only [BitString.card] using
    succWithin_randomNonceStrongGame_sharp (fun n => PMF.uniformOfFintype (BitString (w n)))
      (fun n k x => ghashBits (e n) k (enc n x))
      (fun n => isDeltaUniversalHash_ghashBits_nnreal (e n) (enc n) (hinj n) (hlast n) (hlen n))

/-- **Growing-family asymptotic recovery for nonce-based `ghashBits`**: when `ℓ` is polynomially
bounded and `2 ^ (-w n)` is negligible, every unbounded `NonceForger` family has negligible
SUF-CMA forgery probability. -/
theorem indistinguishable_nonceStrong_ghashBits_of_negligible {F X N : ℕ → Type}
    [∀ n, Field (F n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    (w ℓ : ℕ → ℕ) (hℓ : PolynomiallyBounded ℓ)
    (hw : Negligible fun n => ((2 : ℝ≥0) ^ (w n))⁻¹)
    (e : ∀ n, F n ≃+ BitString (w n)) (enc : ∀ n, X n → List (BitString (w n)))
    (hinj : ∀ n, Function.Injective (enc n))
    (hlast : ∀ n x x', (enc n x).getLastD 0 = (enc n x').getLastD 0 →
      (enc n x).length = (enc n x').length)
    (hlen : ∀ n x, (enc n x).length ≤ ℓ n) :
    Game.Indistinguishable
      (fun (A : ∀ k, NonceForger (X k) (N k) (BitString (w k))) n =>
        nonceStrongGame (PMF.uniformOfFintype (BitString (w n)))
          (fun k x => ghashBits (e n) k (enc n x)) (A n))
      (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  refine (succWithin_nonceStrong_ghashBits w ℓ e enc hinj hlast hlen).indistinguishable_pure_false
    (fun _ : ℕ → Unit => True)
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ => ?_)
  have h1 : Negligible fun n => (ℓ n : ℝ≥0) / (2 : ℝ≥0) ^ (w n) := by
    simpa [div_eq_mul_inv] using hw.polynomiallyBounded_mul hℓ
  exact negligible_of_le (h1.add hw) fun n => max_le le_self_add le_add_self

private theorem isDeltaUniversalHash_gcm_nnreal {F X : Type} [Field F] {ℓ : ℕ}
    (e : F ≃+ BitString 128) (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun k x => ghashBits e k (gcmHashInput (d x) (c x)))
      (((ℓ : ℝ≥0) / (2 : ℝ≥0) ^ 128 : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.coe_div (pow_ne_zero 128 two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using isDeltaUniversalHash_ghashBits_gcmHashInput e d c hinj hd hc hlen

private theorem gcm_inv_two_pow_128_le_div {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((2 : ℝ≥0) ^ 128)⁻¹ ≤ (ℓ : ℝ≥0) / (2 : ℝ≥0) ^ 128 := by
  rw [← one_div]
  gcongr
  exact_mod_cast hℓ

/-- **Concrete 128-bit GCM / GHASH nonce-based SUF-CMA security (`Game.SuccWithin`)**
([BonehShoup2023], §9.7, line (∗)): for any field `F` with additive 128-bit encoding `e`,
associated data `d` and ciphertext `c` shorter than `2 ^ 64` bits and hashing to at most `ℓ`
blocks (including the length block, `1 ≤ ℓ`), nonce-based Carter–Wegman forgery probability is at
most `ℓ / 2 ^ 128`. -/
theorem succWithin_nonceStrong_ghashBits_gcmHashInput {F X N : Type}
    [Field F] [DecidableEq X] [Fintype N] [DecidableEq N]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (e : F ≃+ BitString 128) (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ ℓ) :
    Game.SuccWithin
      (fun (A : NonceForger X N (BitString 128)) (_ : ℕ) =>
        nonceStrongGame (PMF.uniformOfFintype (BitString 128))
          (fun k x => ghashBits e k (gcmHashInput (d x) (c x))) A)
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (ℓ : ℝ≥0) / (2 : ℝ≥0) ^ 128) := by
  intro _ _ A _
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      max_eq_left (gcm_inv_two_pow_128_le_div hℓ)] using
    succWithin_nonceStrongGame
      (K := fun _ => BitString 128) (M := fun _ => X) (N := fun _ => N)
      (Y := fun _ => BitString 128)
      (fun _ => PMF.uniformOfFintype (BitString 128))
      (fun _ k x => ghashBits e k (gcmHashInput (d x) (c x)))
      (fun _ => isDeltaUniversalHash_gcm_nnreal e d c hinj hd hc hlen)
      0 () (fun _ => A) trivial

/-- **Sharp concrete 128-bit GCM / GHASH randomized-nonce SUF-CMA security (`Game.SuccWithin`)**
([BonehShoup2023], §7.4 + §9.7): any `Q`-query `RandomNonceForger` succeeds with probability at
most `Q.choose 2 / |N| + ℓ / 2 ^ 128` whenever `1 ≤ ℓ`. -/
theorem succWithin_randomNonceStrong_ghashBits_gcmHashInput {F X N : Type}
    [Field F] [DecidableEq X] [Fintype N] [Nonempty N] [DecidableEq N]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (e : F ≃+ BitString 128) (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ ℓ) :
    Game.SuccWithin
      (fun (A : RandomNonceForger X N (BitString 128)) (_ : ℕ) =>
        randomNonceStrongGame (PMF.uniformOfFintype (BitString 128))
          (fun k x => ghashBits e k (gcmHashInput (d x) (c x))) A)
      (fun _ Q A => ∀ s, (A.forge s).IsQueryBounded Q)
      (fun _ Q => ((Q.choose 2 : ℕ) : ℝ≥0) / (Fintype.card N : ℝ≥0) +
        (ℓ : ℝ≥0) / (2 : ℝ≥0) ^ 128) := by
  intro _ Q A hq
  simpa only [randomNonceSharpBound, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      max_eq_left (gcm_inv_two_pow_128_le_div hℓ)] using
    succWithin_randomNonceStrongGame_sharp
      (K := fun _ => BitString 128) (M := fun _ => X) (N := fun _ => N)
      (Y := fun _ => BitString 128)
      (fun _ => PMF.uniformOfFintype (BitString 128))
      (fun _ k x => ghashBits e k (gcmHashInput (d x) (c x)))
      (fun _ => isDeltaUniversalHash_gcm_nnreal e d c hinj hd hc hlen)
      0 Q (fun _ => A) hq

end GHASHConcrete

end Cslib.Crypto
