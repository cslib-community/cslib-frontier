/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
public import CslibFrontier.Probability.PMF
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Probability.PMF.Uniform

/-!
# Wesolowski's Verifiable Delay Function proof protocol

Formalizes Wesolowski's verifiable delay function (VDF) evaluation, proof generation, and
verification protocol (Wesolowski, EUROCRYPT 2019) over an arbitrary commutative group `G`:

* `eval x T := x ^ (2 ^ T)` and `iterSquare x T` (computing `x ^ (2 ^ T)` in `T` squarings).
* `quot T ℓ := 2 ^ T / ℓ`, `rem T ℓ := 2 ^ T % ℓ`, and `powTwoMod T ℓ` (computing `2 ^ T % ℓ`
  in `T` modular doublings without materializing `2 ^ T`).
* `prove x T ℓ := x ^ quot T ℓ`, propositional verification
  `verify x y π T ℓ := π ^ ℓ * x ^ rem T ℓ = y`, and computable Boolean verification
  `verifyBool x y π T ℓ`.
* Exact completeness (`verify_prove`, `verifyBool_prove_eq_true`), adaptive-root extraction from a
  forged accepting proof (`extractRoot_of_forged_verify`), coprime challenge proof uniqueness
  (`eq_prove_of_verify_of_coprime`), two-challenge Bézout root combination via `ZPowCoprime`
  (`combineRoots`, `extractCombinedRoot_of_two_verifies`), order-2 (`-1`) subgroup forgery
  (`forge_of_sq_eq_one`, `forge_of_order_dvd`), and finite-challenge probabilistic verifier bounds
  (`probVerify`, `probVerify_true_le_inv_card_of_coprime_no_combine`).

## Main definitions

* `Cslib.Crypto.Protocols.WesolowskiVDF.eval`, `iterSquare`: `x ^ (2 ^ T)` and its `T`-squaring
  computation.
* `Cslib.Crypto.Protocols.WesolowskiVDF.quot`, `rem`, `powTwoMod`: quotient and remainder of
  `2 ^ T` modulo `ℓ`, plus `T`-step modular doubling.
* `Cslib.Crypto.Protocols.WesolowskiVDF.prove`, `verify`, `verifyBool`: prover, propositional
  verifier, and computable verifier.
* `Cslib.Crypto.Protocols.WesolowskiVDF.combineRoots`: Bézout combination of coprime roots via
  `ZPowCoprime`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify`: random-challenge verifier over a nonempty
  finite set `P : Finset ℕ`.

## Main results

* `Cslib.Crypto.Protocols.WesolowskiVDF.iterSquare_eq_eval`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.powTwoMod_eq`: correctness of the `T`-step implementations.
* `Cslib.Crypto.Protocols.WesolowskiVDF.verify_prove`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.verifyBool_eq_decide`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.verifyBool_prove_eq_true`: exact completeness.
* `Cslib.Crypto.Protocols.WesolowskiVDF.extractRoot_of_forged_verify`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.eq_prove_of_verify_of_coprime`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.orderOf_dvd_orderOf_of_pow_eq`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.not_verify_of_not_isPower`: adaptive-root extraction and
  order constraints.
* `Cslib.Crypto.Protocols.WesolowskiVDF.combineRoots_pow`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.extractCombinedRoot_of_two_verifies`: combining coprime
  forgeries into an `(ℓ₁ * ℓ₂)`-th root.
* `Cslib.Crypto.Protocols.WesolowskiVDF.forge_of_order_dvd`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.forge_of_sq_eq_one`: forging against small-order elements
  (in particular order-2 elements like `-1` under odd challenges).
* `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_true_eq`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_true_le_nthPower_card`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_true_le_inv_card_of_coprime_no_combine`:
  exact challenge-set acceptance probabilities and `1 / |P|` soundness under no combined root.

## Scope

Exact algebraic and finite-distribution properties over an arbitrary commutative group `G`; no
computational PPT model, time-lock / sequentiality hardness assumption, Fiat–Shamir challenge hash,
or quotient-group construction `G / {±1}` is formalized here. The original EUROCRYPT 2019 paper by
Wesolowski was not consulted for theorem or page numbers.

## References

* B. Wesolowski, *Efficient Verifiable Delay Functions*, EUROCRYPT 2019.
-/

public section

namespace Cslib.Crypto.Protocols.WesolowskiVDF

open Cslib.Probability
open scoped ENNReal

section Core

/-- Quotient `⌊2 ^ T / ℓ⌋` used by the Wesolowski prover. -/
@[expose] def quot (T ℓ : ℕ) : ℕ :=
  2 ^ T / ℓ

/-- Remainder `2 ^ T % ℓ` used by the Wesolowski verifier. -/
@[expose] def rem (T ℓ : ℕ) : ℕ :=
  2 ^ T % ℓ

/-- `T`-step modular doubling modulo `ℓ`: computes `2 ^ T % ℓ` without materializing `2 ^ T`. -/
@[expose] def powTwoMod : ℕ → ℕ → ℕ
  | 0, ℓ => 1 % ℓ
  | T + 1, ℓ => (2 * powTwoMod T ℓ) % ℓ

/-- Modular doubling over `T` steps matches `2 ^ T % ℓ` for all `T` and `ℓ` (including `ℓ = 0`).
-/
theorem powTwoMod_eq (T ℓ : ℕ) : powTwoMod T ℓ = 2 ^ T % ℓ := by
  induction T with
  | zero => simp [powTwoMod]
  | succ T ih =>
    rw [powTwoMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

variable {G : Type*} [CommGroup G]

/-- Single group squaring helper, avoiding non-monadic `let` bindings in `iterSquare`. -/
@[expose] def groupSquare (y : G) : G :=
  y * y

/-- Sequential VDF evaluation `x ^ (2 ^ T)` over `G`. -/
@[expose] def eval (x : G) (T : ℕ) : G :=
  x ^ (2 ^ T)

/-- Sequential `T`-step repeated squaring in `G`. -/
@[expose] def iterSquare (x : G) : ℕ → G
  | 0 => x
  | T + 1 => groupSquare (iterSquare x T)

/-- Repeated squaring over `T` steps equals `eval x T = x ^ (2 ^ T)`. -/
theorem iterSquare_eq_eval (x : G) (T : ℕ) : iterSquare x T = eval x T := by
  induction T with
  | zero => simp [iterSquare, eval]
  | succ T ih =>
    rw [iterSquare, groupSquare, ih, eval, eval, pow_succ, pow_mul, sq]

/-- Wesolowski prover output `π = x ^ ⌊2 ^ T / ℓ⌋`. -/
@[expose] def prove (x : G) (T ℓ : ℕ) : G :=
  x ^ quot T ℓ

/-- Propositional Wesolowski verifier: `π ^ ℓ * x ^ (2 ^ T % ℓ) = y`. -/
@[expose] def verify (x y π : G) (T ℓ : ℕ) : Prop :=
  π ^ ℓ * x ^ rem T ℓ = y

/-- Computable Boolean Wesolowski verifier using `powTwoMod T ℓ` so concrete checks avoid
materializing `2 ^ T`. -/
@[expose] def verifyBool [DecidableEq G] (x y π : G) (T ℓ : ℕ) : Bool :=
  decide (π ^ ℓ * x ^ powTwoMod T ℓ = y)

/-- Computable `Decidable` instance for `verify`. -/
instance instDecidableVerify [DecidableEq G] (x y π : G) (T ℓ : ℕ) :
    Decidable (verify x y π T ℓ) :=
  inferInstanceAs (Decidable (π ^ ℓ * x ^ rem T ℓ = y))

/-- `verifyBool` decides `verify` for every group element, iteration count, and challenge. -/
theorem verifyBool_eq_decide [DecidableEq G] (x y π : G) (T ℓ : ℕ) :
    verifyBool x y π T ℓ = decide (verify x y π T ℓ) := by
  simp only [verifyBool, powTwoMod_eq]
  exact decide_eq_decide.mpr Iff.rfl

/-- `verifyBool x y π T ℓ = true` holds if and only if `verify x y π T ℓ` holds. -/
theorem verifyBool_eq_true_iff [DecidableEq G] (x y π : G) (T ℓ : ℕ) :
    verifyBool x y π T ℓ = true ↔ verify x y π T ℓ := by
  rw [verifyBool_eq_decide, decide_eq_true_eq]

/-- Honest completeness: `prove x T ℓ` always satisfies `verify x (eval x T) (prove x T ℓ) T ℓ`. -/
theorem verify_prove (x : G) (T ℓ : ℕ) : verify x (eval x T) (prove x T ℓ) T ℓ := by
  simp only [verify, prove, eval, quot, rem, ← pow_mul, ← pow_add]
  rw [mul_comm (2 ^ T / ℓ) ℓ, Nat.div_add_mod (2 ^ T) ℓ]

/-- Honest completeness in computable Boolean form. -/
theorem verifyBool_prove_eq_true [DecidableEq G] (x : G) (T ℓ : ℕ) :
    verifyBool x (eval x T) (prove x T ℓ) T ℓ = true :=
  (verifyBool_eq_true_iff x (eval x T) (prove x T ℓ) T ℓ).mpr (verify_prove x T ℓ)

end Core

section Extraction

variable {G : Type*} [CommGroup G]

/-- Discrepancy root identity: any proof `π` satisfying `verify x y π T ℓ` yields an `ℓ`-th root
`w := π * (prove x T ℓ)⁻¹` of `u := y * (eval x T)⁻¹`. -/
theorem extractRoot_of_verify {x y π : G} {T ℓ : ℕ} (hver : verify x y π T ℓ) :
    (π * (prove x T ℓ)⁻¹) ^ ℓ = y * (eval x T)⁻¹ := by
  have hcomp : (prove x T ℓ) ^ ℓ * x ^ rem T ℓ = eval x T := verify_prove x T ℓ
  rw [mul_pow, inv_pow]
  calc π ^ ℓ * ((prove x T ℓ) ^ ℓ)⁻¹
      = (π ^ ℓ * x ^ rem T ℓ) * (x ^ rem T ℓ)⁻¹ * ((prove x T ℓ) ^ ℓ)⁻¹ := by
          group
    _ = y * (x ^ rem T ℓ * (prove x T ℓ) ^ ℓ)⁻¹ := by
          rw [hver, mul_assoc, ← mul_inv_rev, mul_comm ((prove x T ℓ) ^ ℓ) (x ^ rem T ℓ)]
    _ = y * (eval x T)⁻¹ := by
          rw [mul_comm (x ^ rem T ℓ), hcomp]

/-- Adaptive-root extraction from a forged accepting proof (`y ≠ eval x T`): `u := y * (eval x T)⁻¹`
is nontrivial (`u ≠ 1`) and `w := π * (prove x T ℓ)⁻¹` satisfies `w ^ ℓ = u`. -/
theorem extractRoot_of_forged_verify {x y π : G} {T ℓ : ℕ}
    (hver : verify x y π T ℓ) (hne : y ≠ eval x T) :
    y * (eval x T)⁻¹ ≠ 1 ∧ (π * (prove x T ℓ)⁻¹) ^ ℓ = y * (eval x T)⁻¹ :=
  ⟨fun h => hne (mul_inv_eq_one.mp h), extractRoot_of_verify hver⟩

/-- Uniqueness of valid proofs when `ℓ` is coprime to the group order `Fintype.card G`: if `π`
passes verification for `y = eval x T`, then `π = prove x T ℓ`. -/
theorem eq_prove_of_verify_of_coprime [Fintype G] {x π : G} {T ℓ : ℕ}
    (hver : verify x (eval x T) π T ℓ) (hcop : Nat.Coprime ℓ (Fintype.card G)) :
    π = prove x T ℓ := by
  have hw := extractRoot_of_verify hver
  rw [mul_inv_cancel] at hw
  have hcard : (π * (prove x T ℓ)⁻¹) ^ Fintype.card G = 1 := pow_card_eq_one
  have hdvd : orderOf (π * (prove x T ℓ)⁻¹) ∣ Nat.gcd ℓ (Fintype.card G) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hw) (orderOf_dvd_of_pow_eq_one hcard)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hdvd)

/-- If `w ^ ℓ = u`, then `orderOf u ∣ orderOf w`. -/
theorem orderOf_dvd_orderOf_of_pow_eq {w u : G} {ℓ : ℕ} (hpow : w ^ ℓ = u) :
    orderOf u ∣ orderOf w := by
  refine orderOf_dvd_of_pow_eq_one ?_
  calc u ^ orderOf w = (w ^ ℓ) ^ orderOf w := by rw [hpow]
    _ = (w ^ orderOf w) ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 1 := by rw [pow_orderOf_eq_one, one_pow]

/-- If `y * (eval x T)⁻¹` has no `ℓ`-th root in `G`, no proof `π` can satisfy `verify x y π T ℓ`.
-/
theorem not_verify_of_not_isPower {x y π : G} {T ℓ : ℕ}
    (hno : ¬ ∃ w : G, w ^ ℓ = y * (eval x T)⁻¹) :
    ¬ verify x y π T ℓ :=
  fun hver => hno ⟨π * (prove x T ℓ)⁻¹, extractRoot_of_verify hver⟩

/-- Bézout combination of coprime roots `w₁ ^ ℓ₁ = u` and `w₂ ^ ℓ₂ = u`, producing an
`(ℓ₁ * ℓ₂)`-th root of `u` via `ZPowCoprime`. -/
@[expose] def combineRoots (w₁ w₂ : G) (ℓ₁ ℓ₂ : ℕ) : G :=
  w₂ ^ Nat.gcdA ℓ₁ ℓ₂ * w₁ ^ Nat.gcdB ℓ₁ ℓ₂

/-- Correctness of `combineRoots`: for coprime `ℓ₁, ℓ₂` and `w₁ ^ ℓ₁ = u`, `w₂ ^ ℓ₂ = u`,
`combineRoots w₁ w₂ ℓ₁ ℓ₂` is an `(ℓ₁ * ℓ₂)`-th root of `u`. -/
theorem combineRoots_pow {w₁ w₂ u : G} {ℓ₁ ℓ₂ : ℕ} (hcop : Nat.Coprime ℓ₁ ℓ₂)
    (h₁ : w₁ ^ ℓ₁ = u) (h₂ : w₂ ^ ℓ₂ = u) :
    combineRoots w₁ w₂ ℓ₁ ℓ₂ ^ (ℓ₁ * ℓ₂) = u := by
  have hbez : (ℓ₁ : ℤ) * Nat.gcdA ℓ₁ ℓ₂ + (ℓ₂ : ℤ) * Nat.gcdB ℓ₁ ℓ₂ = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  have heq : w₁ ^ (ℓ₁ : ℤ) = w₂ ^ (ℓ₂ : ℤ) := by
    rw [zpow_natCast, zpow_natCast, h₁, h₂]
  have hpow₁ : (combineRoots w₁ w₂ ℓ₁ ℓ₂) ^ (ℓ₁ : ℤ) = w₂ :=
    (Commute.all w₁ w₂).zpow_mul_zpow_zpow_eq_right hbez heq
  rw [pow_mul, ← zpow_natCast (combineRoots w₁ w₂ ℓ₁ ℓ₂) ℓ₁, hpow₁, h₂]

/-- Two forged Wesolowski proofs for the same `(x, y, T)` under coprime challenges `ℓ₁, ℓ₂`
combine via `combineRoots` into an explicit `(ℓ₁ * ℓ₂)`-th root of `y * (eval x T)⁻¹`. -/
theorem extractCombinedRoot_of_two_verifies {x y π₁ π₂ : G} {T ℓ₁ ℓ₂ : ℕ}
    (hcop : Nat.Coprime ℓ₁ ℓ₂) (h₁ : verify x y π₁ T ℓ₁) (h₂ : verify x y π₂ T ℓ₂) :
    combineRoots (π₁ * (prove x T ℓ₁)⁻¹) (π₂ * (prove x T ℓ₂)⁻¹) ℓ₁ ℓ₂ ^ (ℓ₁ * ℓ₂) =
      y * (eval x T)⁻¹ :=
  combineRoots_pow hcop (extractRoot_of_verify h₁) (extractRoot_of_verify h₂)

/-- Forgery using a discrepancy `u` whose order divides `d` whenever `Nat.Coprime ℓ d`:
`π := u ^ Nat.gcdA ℓ d * prove x T ℓ` makes `verify x (u * eval x T) π T ℓ` hold. -/
theorem forge_of_order_dvd {x u : G} {T ℓ d : ℕ} (hud : u ^ d = 1) (hcop : Nat.Coprime ℓ d) :
    verify x (u * eval x T) (u ^ Nat.gcdA ℓ d * prove x T ℓ) T ℓ := by
  have hbez : (ℓ : ℤ) * Nat.gcdA ℓ d + (d : ℤ) * Nat.gcdB ℓ d = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  have hpow : (u ^ Nat.gcdA ℓ d) ^ ℓ = u := by
    rw [← zpow_natCast (u ^ Nat.gcdA ℓ d) ℓ, ← zpow_mul, mul_comm (Nat.gcdA ℓ d) (ℓ : ℤ)]
    have hsplit : (ℓ : ℤ) * Nat.gcdA ℓ d = 1 + (d : ℤ) * (-Nat.gcdB ℓ d) := by linarith
    rw [hsplit, zpow_add, zpow_one, zpow_mul, zpow_natCast, hud, one_zpow, mul_one]
  calc (u ^ Nat.gcdA ℓ d * prove x T ℓ) ^ ℓ * x ^ rem T ℓ
      = (u ^ Nat.gcdA ℓ d) ^ ℓ * ((prove x T ℓ) ^ ℓ * x ^ rem T ℓ) := by
          rw [mul_pow, mul_assoc]
    _ = u * eval x T := by
          rw [hpow, verify_prove]

/-- Forgery against order-2 discrepancy elements (`u ^ 2 = 1`, e.g. `u = -1` in `(ZMod N)ˣ`): for
every odd challenge `ℓ`, `π := u * prove x T ℓ` is accepted for `y = u * eval x T`. -/
theorem forge_of_sq_eq_one {x u : G} {T ℓ : ℕ} (hu : u ^ 2 = 1) (hodd : ℓ % 2 = 1) :
    verify x (u * eval x T) (u * prove x T ℓ) T ℓ := by
  have huℓ : u ^ ℓ = u := by
    calc u ^ ℓ = u ^ (2 * (ℓ / 2) + ℓ % 2) := by rw [Nat.div_add_mod ℓ 2]
      _ = (u ^ 2) ^ (ℓ / 2) * u ^ (ℓ % 2) := by rw [pow_add, pow_mul]
      _ = u := by rw [hu, one_pow, one_mul, hodd, pow_one]
  calc (u * prove x T ℓ) ^ ℓ * x ^ rem T ℓ
      = u ^ ℓ * ((prove x T ℓ) ^ ℓ * x ^ rem T ℓ) := by rw [mul_pow, mul_assoc]
    _ = u * eval x T := by rw [huℓ, verify_prove]

end Extraction

section Probabilistic

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Random-challenge Wesolowski verifier: draws `ℓ` uniformly from nonempty finite challenge set
`P` and returns `verifyBool x y (π ℓ) T ℓ`. -/
@[expose] noncomputable def probVerify (P : Finset ℕ) (hP : P.Nonempty) (x y : G)
    (π : ℕ → G) (T : ℕ) : PMF Bool :=
  (PMF.uniformOfFinset P hP).map fun ℓ => verifyBool x y (π ℓ) T ℓ

/-- Exact acceptance probability of `probVerify`: the fraction of challenges in `P` whose proof
`π ℓ` passes `verifyBool`. -/
theorem probVerify_true_eq (P : Finset ℕ) (hP : P.Nonempty) (x y : G) (π : ℕ → G) (T : ℕ) :
    probVerify P hP x y π T true =
      (P.filter fun ℓ => verifyBool x y (π ℓ) T ℓ).card * (P.card : ℝ≥0∞)⁻¹ := by
  have houter := Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset P hP
    {ℓ | verifyBool x y (π ℓ) T ℓ = true}
  have hmap : probVerify P hP x y π T true =
      (PMF.uniformOfFinset P hP).toOuterMeasure {ℓ | verifyBool x y (π ℓ) T ℓ = true} := by
    rw [probVerify, PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ℓ => ?_
    by_cases h : verifyBool x y (π ℓ) T ℓ = true
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte]
    · have hf : verifyBool x y (π ℓ) T ℓ = false := Bool.eq_false_iff.mpr h
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hf, Bool.false_eq_true, ↓reduceIte,
        Bool.true_eq_false]
  rw [hmap, houter]
  have hfilt : P.filter (· ∈ {ℓ | verifyBool x y (π ℓ) T ℓ = true}) =
      P.filter fun ℓ => verifyBool x y (π ℓ) T ℓ := by
    ext ℓ
    simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  rw [hfilt]

/-- Completeness of `probVerify`: honest proofs on `P` are accepted with probability `1`. -/
theorem probVerify_eq_pure_true_of_eval (P : Finset ℕ) (hP : P.Nonempty) (x : G) (π : ℕ → G)
    (T : ℕ) (hπ : ∀ ℓ ∈ P, π ℓ = prove x T ℓ) :
    probVerify P hP x (eval x T) π T = PMF.pure true := by
  ext b
  have htrue : probVerify P hP x (eval x T) π T true = 1 := by
    rw [probVerify_true_eq]
    have hfilt : (P.filter fun ℓ => verifyBool x (eval x T) (π ℓ) T ℓ) = P := by
      refine Finset.filter_true_of_mem fun ℓ hℓ => ?_
      rw [hπ ℓ hℓ]
      exact verifyBool_prove_eq_true x T ℓ
    rw [hfilt, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hP.card_pos.ne')
      (ENNReal.natCast_ne_top P.card)]
  rcases b with _ | _
  · have hsum := (probVerify P hP x (eval x T) π T).tsum_coe
    rw [tsum_bool, htrue] at hsum
    have hfalse : probVerify P hP x (eval x T) π T false = 0 := by
      have hsub := congrArg (· - (1 : ℝ≥0∞)) hsum
      rw [ENNReal.add_sub_cancel_right ENNReal.one_ne_top, tsub_self] at hsub
      exact hsub
    simp only [hfalse, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte]
  · simp only [htrue, PMF.pure_apply, ↓reduceIte]

/-- Over a finite group `G`, the acceptance probability of `probVerify` on any proof strategy `π`
is bounded above by the fraction of challenges `ℓ ∈ P` for which `y * (eval x T)⁻¹` is an
`ℓ`-th power in `G`. -/
theorem probVerify_true_le_nthPower_card [Fintype G] (P : Finset ℕ) (hP : P.Nonempty)
    (x y : G) (π : ℕ → G) (T : ℕ) :
    probVerify P hP x y π T true ≤
      (P.filter fun ℓ => ∃ w : G, w ^ ℓ = y * (eval x T)⁻¹).card * (P.card : ℝ≥0∞)⁻¹ := by
  rw [probVerify_true_eq]
  refine mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card fun ℓ hℓ => ?_)) zero_le
  rw [Finset.mem_filter] at hℓ ⊢
  exact ⟨hℓ.left, π ℓ * (prove x T ℓ)⁻¹,
    extractRoot_of_verify ((verifyBool_eq_true_iff x y (π ℓ) T ℓ).mp hℓ.right)⟩

/-- If no challenge `ℓ ∈ P` admits an `ℓ`-th root of `y * (eval x T)⁻¹` in `G`, then `probVerify`
rejects with probability `1`. -/
theorem probVerify_eq_pure_false_of_no_root (P : Finset ℕ) (hP : P.Nonempty) (x y : G)
    (π : ℕ → G) (T : ℕ) (hno : ∀ ℓ ∈ P, ¬ ∃ w : G, w ^ ℓ = y * (eval x T)⁻¹) :
    probVerify P hP x y π T = PMF.pure false := by
  ext b
  have htrue : probVerify P hP x y π T true = 0 := by
    rw [probVerify_true_eq]
    have hfilt : (P.filter fun ℓ => verifyBool x y (π ℓ) T ℓ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ℓ hℓ
      rw [verifyBool_eq_true_iff]
      exact not_verify_of_not_isPower (hno ℓ hℓ)
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_mul]
  rcases b with _ | _
  · have hsum := (probVerify P hP x y π T).tsum_coe
    rw [tsum_bool, htrue, add_zero] at hsum
    simp only [hsum, PMF.pure_apply, ↓reduceIte]
  · simp only [htrue, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]

/-- **1 / |P| adaptive-root soundness bound**: for a nonempty challenge set `P` of pairwise coprime
exponents, if the discrepancy `y * (eval x T)⁻¹` admits no `(ℓ₁ * ℓ₂)`-th root in `G` for any
distinct `ℓ₁, ℓ₂ ∈ P`, then `probVerify` accepts with probability at most `|P|⁻¹`. -/
theorem probVerify_true_le_inv_card_of_coprime_no_combine (P : Finset ℕ) (hP : P.Nonempty)
    (x y : G) (π : ℕ → G) (T : ℕ)
    (hcop : ∀ ℓ₁ ∈ P, ∀ ℓ₂ ∈ P, ℓ₁ ≠ ℓ₂ → Nat.Coprime ℓ₁ ℓ₂)
    (hnoprod : ∀ ℓ₁ ∈ P, ∀ ℓ₂ ∈ P, ℓ₁ ≠ ℓ₂ → ¬ ∃ w : G, w ^ (ℓ₁ * ℓ₂) = y * (eval x T)⁻¹) :
    probVerify P hP x y π T true ≤ (P.card : ℝ≥0∞)⁻¹ := by
  rw [probVerify_true_eq]
  have hcard : (P.filter fun ℓ => verifyBool x y (π ℓ) T ℓ).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ => ?_
    rw [Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hv₁ : verify x y (π ℓ₁) T ℓ₁ :=
      (verifyBool_eq_true_iff x y (π ℓ₁) T ℓ₁).mp h₁.right
    have hv₂ : verify x y (π ℓ₂) T ℓ₂ :=
      (verifyBool_eq_true_iff x y (π ℓ₂) T ℓ₂).mp h₂.right
    exact hnoprod ℓ₁ h₁.left ℓ₂ h₂.left hne
      ⟨combineRoots (π ℓ₁ * (prove x T ℓ₁)⁻¹) (π ℓ₂ * (prove x T ℓ₂)⁻¹) ℓ₁ ℓ₂,
        extractCombinedRoot_of_two_verifies (hcop ℓ₁ h₁.left ℓ₂ h₂.left hne) hv₁ hv₂⟩
  calc ((P.filter fun ℓ => verifyBool x y (π ℓ) T ℓ).card : ℝ≥0∞) * (P.card : ℝ≥0∞)⁻¹
      ≤ (1 : ℝ≥0∞) * (P.card : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
    _ = (P.card : ℝ≥0∞)⁻¹ := one_mul _

end Probabilistic

end Cslib.Crypto.Protocols.WesolowskiVDF
