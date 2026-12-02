/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Basic

/-!
# Pietrzak Recursive Halving Verifiable Delay Function

This module formalizes the recursive halving proof protocol of Krzysztof Pietrzak,
*Simple Verifiable Delay Functions* (ITCS 2019), over an arbitrary commutative group `[CommGroup G]`
(written multiplicatively).

For `k : ℕ`, the protocol proves a claim `inst : VdfInstance G` asserting
`inst.y = eval inst.x (2 ^ k) = inst.x ^ (2 ^ (2 ^ k))` (`2 ^ k` sequential squarings):
* At `k = 0` (`1` squaring), verification directly checks `inst.y = inst.x ^ 2`.
* At `k + 1` (`2 ^ (k + 1) = 2 * 2 ^ k` squarings), the prover supplies the midpoint
  `μ = eval inst.x (2 ^ k) = iterSquare inst.x (2 ^ k)` (`Fin.head` / `π 0`), receives a
  challenge `r₀ : ℕ` (`r 0`), folds the instance into
  `foldInstance inst μ r₀ = ⟨inst.x ^ r₀ * μ, μ ^ r₀ * inst.y⟩`, and recurses on the `k`-round
  claim for `2 ^ k` squarings.

## Main definitions

* `Cslib.Crypto.Protocols.PietrzakVDF.VdfInstance`: pair `(x, y)` representing a VDF evaluation
  claim.
* `Cslib.Crypto.Protocols.PietrzakVDF.eval`: `x ^ (2 ^ T)` specification of `T` sequential
  squarings.
* `Cslib.Crypto.Protocols.PietrzakVDF.iterSquare`: computable `T`-step iterative squaring.
* `Cslib.Crypto.Protocols.PietrzakVDF.foldInstance`: single Pietrzak halving fold
  `⟨x ^ r * μ, μ ^ r * y⟩`.
* `Cslib.Crypto.Protocols.PietrzakVDF.prove`: `k`-round recursive prover outputting `Fin k → G`.
* `Cslib.Crypto.Protocols.PietrzakVDF.verify`,
  `Cslib.Crypto.Protocols.PietrzakVDF.verifyBool`: `k`-round recursive verifier and decidable
  boolean verifier.
* `Cslib.Crypto.Protocols.PietrzakVDF.stepInstance`: intermediate `VdfInstance G` entering each
  round `j : Fin (k + 1)`.

## Main results

* `Cslib.Crypto.Protocols.PietrzakVDF.iterSquare_eq_eval`: iterative squaring computes `eval`.
* `Cslib.Crypto.Protocols.PietrzakVDF.verifyBool_eq_true_iff`: boolean verifier equivalence.
* `Cslib.Crypto.Protocols.PietrzakVDF.verify_prove`,
  `Cslib.Crypto.Protocols.PietrzakVDF.verifyBool_prove_eq_true`: exact recursive completeness for
  every `k`, `x`, and challenge vector `r`.
* `Cslib.Crypto.Protocols.PietrzakVDF.halving_sound_honest_mid`,
  `Cslib.Crypto.Protocols.PietrzakVDF.halving_sound_dishonest_mid_extract`,
  `Cslib.Crypto.Protocols.PietrzakVDF.halving_soundness`: single-step halving soundness — an
  honest midpoint preserves falsity for every challenge, while any two distinct accepting challenges
  on a dishonest midpoint extract a nontrivial element `u := μ * (eval inst.x t)⁻¹ ≠ 1` with
  `u ^ (r₂ - r₁) = 1`.
* `Cslib.Crypto.Protocols.PietrzakVDF.exists_dishonest_round_of_verify`,
  `Cslib.Crypto.Protocols.PietrzakVDF.exists_lowOrder_of_fork`,
  `Cslib.Crypto.Protocols.PietrzakVDF.one_lt_orderOf_and_dvd_of_pow_eq_one`,
  `Cslib.Crypto.Protocols.PietrzakVDF.eq_one_of_pow_eq_one_of_coprime`: multi-round induction
  locating a round `j : Fin k` where a false claim becomes true via a dishonest midpoint, and
  extracting a nontrivial low-order element (`u ≠ 1`, `u ^ |r' - r j| = 1`, `1 < orderOf u` in
  finite `G`, impossible when coprime to `card G`) from any rewound challenge at round `j`.

## Scope

* Covers the group-algebraic halving protocol of Pietrzak (ITCS 2019) and per-round fork
  extraction; `exists_lowOrder_of_fork` assumes a second challenge `r' ≠ r j` whose folded claim
  at round `j` holds (full tree-rewinding of an interactive prover is out of scope).
* The Fiat–Shamir non-interactive random-oracle transform and asymptotic hardness games (Low-Order
  Assumption, repeated-squaring time-lock assumption) are out of scope; soundness is stated
  directly as exact algebraic extraction of a nontrivial finite-order discrepancy `u ≠ 1` with
  `u ^ k = 1` from a rewinding fork.
-/

public section

namespace Cslib.Crypto.Protocols.PietrzakVDF

/-- Claim `(x, y)` asserting that `y` equals `eval x (2 ^ k)` for the protocol round count `k`. -/
structure VdfInstance (G : Type*) where
  /-- Base group element `x`. -/
  x : G
  /-- Claimed output group element `y`. -/
  y : G
  deriving DecidableEq

section Protocol

variable {G : Type*} [CommGroup G]

/-- Specification of `T` sequential squarings in `G`: `eval x T = x ^ (2 ^ T)`. -/
@[expose]
def eval (x : G) (T : ℕ) : G :=
  x ^ (2 ^ T)

/-- Computable `T`-step iterative squaring in `G`, avoiding computing the `2 ^ T` exponent. -/
@[expose]
def iterSquare (x : G) : ℕ → G
  | 0 => x
  | t + 1 => iterSquare (x * x) t

/-- Single Pietrzak halving fold combining claim `inst`, midpoint `μ`, and challenge `r`. -/
@[expose]
def foldInstance (inst : VdfInstance G) (μ : G) (r : ℕ) : VdfInstance G where
  x := inst.x ^ r * μ
  y := μ ^ r * inst.y

/-- `k`-round recursive Pietrzak prover for `2 ^ k` squarings from `x` under challenges
`r : Fin k → ℕ`, outputting the vector of midpoints `π : Fin k → G`. -/
@[expose]
def prove : (k : ℕ) → G → (Fin k → ℕ) → Fin k → G
  | 0, _, _ => Fin.elim0
  | k + 1, x, r =>
      Fin.cases (iterSquare x (2 ^ k))
        (prove k (x ^ r 0 * iterSquare x (2 ^ k)) (Fin.tail r))

/-- `k`-round recursive Pietrzak verifier checking `inst.y = eval inst.x (2 ^ k)`. -/
@[expose]
def verify : (k : ℕ) → VdfInstance G → (Fin k → ℕ) → (Fin k → G) → Prop
  | 0, inst, _, _ => inst.y = inst.x ^ 2
  | k + 1, inst, r, π =>
      verify k (foldInstance inst (π 0) (r 0)) (Fin.tail r) (Fin.tail π)

/-- Computable boolean `k`-round recursive Pietrzak verifier. -/
@[expose]
def verifyBool [DecidableEq G] :
    (k : ℕ) → VdfInstance G → (Fin k → ℕ) → (Fin k → G) → Bool
  | 0, inst, _, _ => decide (inst.y = inst.x ^ 2)
  | k + 1, inst, r, π =>
      verifyBool k (foldInstance inst (π 0) (r 0)) (Fin.tail r) (Fin.tail π)

/-- Intermediate `VdfInstance G` entering round `j : Fin (k + 1)` of a `k`-round verification. -/
@[expose]
def stepInstance :
    (k : ℕ) → VdfInstance G → (Fin k → ℕ) → (Fin k → G) → Fin (k + 1) → VdfInstance G
  | _, inst, _, _, ⟨0, _⟩ => inst
  | k + 1, inst, r, π, ⟨j + 1, hj⟩ =>
      stepInstance k (foldInstance inst (π 0) (r 0)) (Fin.tail r) (Fin.tail π)
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Base step of `stepInstance`: round `0` sees the initial instance `inst`. -/
theorem stepInstance_zero (k : ℕ) (inst : VdfInstance G) (r : Fin k → ℕ) (π : Fin k → G) :
    stepInstance k inst r π 0 = inst := by
  cases k <;> rfl

/-- Recursive step of `stepInstance`: round `j.succ` equals round `j` on the folded claim. -/
theorem stepInstance_succ (k : ℕ) (inst : VdfInstance G) (r : Fin (k + 1) → ℕ)
    (π : Fin (k + 1) → G) (j : Fin (k + 1)) :
    stepInstance (k + 1) inst r π j.succ =
      stepInstance k (foldInstance inst (π 0) (r 0)) (Fin.tail r) (Fin.tail π) j := by
  cases j
  rfl

private lemma tail_cases {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) :
    Fin.tail (Fin.cases (motive := fun _ => α) a f) = f :=
  rfl

/-- Equivalence between `iterSquare x T` and `eval x T = x ^ (2 ^ T)`. -/
theorem iterSquare_eq_eval (x : G) (T : ℕ) : iterSquare x T = eval x T := by
  induction T generalizing x with
  | zero =>
      simp [iterSquare, eval]
  | succ t ih =>
      rw [iterSquare, ih (x * x), eval, eval, ← sq, ← pow_mul, Nat.pow_succ']

/-- `eval` at `T + 1` squares `eval x T`. -/
theorem eval_succ (x : G) (T : ℕ) : eval x (T + 1) = (eval x T) ^ 2 := by
  simp only [eval, Nat.pow_succ, pow_mul]

/-- Base `k = 0` evaluation `eval x (2 ^ 0)` equals `x ^ 2`. -/
theorem eval_pow_zero (x : G) : eval x (2 ^ 0) = x ^ 2 := by
  simp [eval]

/-- Splitting `eval x (2 * t)` into two `t`-squaring halves: `eval (eval x t) t = eval x (2 * t)`.
Equivalently `(eval x t) ^ (2 ^ t) = eval x (2 * t)`. -/
theorem eval_two_mul (x : G) (t : ℕ) : (eval x t) ^ (2 ^ t) = eval x (2 * t) := by
  simp only [eval, ← pow_mul, two_mul, pow_add]

/-- Single halving step identity: folding with honest midpoint `μ = eval x t` maps
`eval x (2 * t)` to `eval (x ^ r * μ) t`. -/
theorem eval_fold_honest (x : G) (t r : ℕ) :
    eval (x ^ r * eval x t) t = (eval x t) ^ r * eval x (2 * t) := by
  rw [eval, mul_pow, ← pow_mul, mul_comm r (2 ^ t), pow_mul, ← eval, eval_two_mul]

/-- Equivalence between `verifyBool` and `verify`. -/
theorem verifyBool_eq_true_iff [DecidableEq G] (k : ℕ) (inst : VdfInstance G)
    (r : Fin k → ℕ) (π : Fin k → G) :
    verifyBool k inst r π = true ↔ verify k inst r π := by
  induction k generalizing inst with
  | zero =>
      simp [verifyBool, verify]
  | succ k ih =>
      rw [verifyBool, verify]
      exact ih (foldInstance inst (π 0) (r 0)) (Fin.tail r) (Fin.tail π)

/-- **Recursive completeness**: honest `prove k x r` is accepted by `verify` for every round count
`k`, base `x`, and challenge vector `r`. -/
theorem verify_prove (k : ℕ) (x : G) (r : Fin k → ℕ) :
    verify k ⟨x, eval x (2 ^ k)⟩ r (prove k x r) := by
  induction k generalizing x with
  | zero =>
      simp [verify, eval]
  | succ k ih =>
      rw [verify, prove]
      simp only [Fin.cases_zero, tail_cases, foldInstance]
      have hid : (iterSquare x (2 ^ k)) ^ r 0 * eval x (2 ^ (k + 1)) =
          eval (x ^ r 0 * iterSquare x (2 ^ k)) (2 ^ k) := by
        rw [iterSquare_eq_eval, Nat.pow_succ', eval_fold_honest]
      rw [hid]
      exact ih (x ^ r 0 * iterSquare x (2 ^ k)) (Fin.tail r)

/-- **Boolean recursive completeness**: honest `prove k x r` passes `verifyBool` for every `k`,
`x`, and `r`. -/
theorem verifyBool_prove_eq_true [DecidableEq G] (k : ℕ) (x : G) (r : Fin k → ℕ) :
    verifyBool k ⟨x, eval x (2 ^ k)⟩ r (prove k x r) = true :=
  (verifyBool_eq_true_iff k ⟨x, eval x (2 ^ k)⟩ r (prove k x r)).mpr (verify_prove k x r)

/-! ### Single-step and multi-round halving soundness -/

/-- **Single-step soundness, honest-midpoint case**: if `inst.y ≠ eval inst.x (2 * t)` and the
prover submits the honest midpoint `μ = eval inst.x t`, then for EVERY challenge `r : ℕ`, the folded
instance remains false: `(foldInstance inst μ r).y ≠ eval (foldInstance inst μ r).x t`. -/
theorem halving_sound_honest_mid (inst : VdfInstance G) (t : ℕ)
    (hy_ne : inst.y ≠ eval inst.x (2 * t)) {μ : G} (hμ : μ = eval inst.x t) (r : ℕ) :
    (foldInstance inst μ r).y ≠ eval (foldInstance inst μ r).x t := by
  intro hfold
  apply hy_ne
  rw [hμ] at hfold
  simp only [foldInstance, eval_fold_honest] at hfold
  exact mul_left_cancel hfold

private lemma eq_of_fold_dishonest (inst : VdfInstance G) (t r : ℕ) {μ : G}
    (hfold : (foldInstance inst μ r).y = eval (foldInstance inst μ r).x t) :
    (μ * (eval inst.x t)⁻¹) ^ r * inst.y = μ ^ (2 ^ t) := by
  simp only [foldInstance, eval] at hfold
  rw [mul_pow, ← pow_mul, mul_comm r (2 ^ t), pow_mul] at hfold
  calc
    (μ * (eval inst.x t)⁻¹) ^ r * inst.y
      = ((eval inst.x t) ^ r)⁻¹ * (μ ^ r * inst.y) := by
        rw [mul_pow, inv_pow, mul_comm (μ ^ r), mul_assoc]
    _ = ((eval inst.x t) ^ r)⁻¹ * ((eval inst.x t) ^ r * μ ^ (2 ^ t)) := by
        rw [hfold, eval]
    _ = μ ^ (2 ^ t) := inv_mul_cancel_left ((eval inst.x t) ^ r) (μ ^ (2 ^ t))

/-- **Single-step soundness, dishonest-midpoint low-order extraction**: if `μ ≠ eval inst.x t`
and two distinct challenges `r₁ < r₂` both make the folded claim hold, then `u := μ * (eval inst.x
t)⁻¹` satisfies `u ≠ 1` and `u ^ (r₂ - r₁) = 1`. -/
theorem halving_sound_dishonest_mid_extract (inst : VdfInstance G) (t : ℕ)
    {μ : G} (hμ_ne : μ ≠ eval inst.x t) {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    (h₁ : (foldInstance inst μ r₁).y = eval (foldInstance inst μ r₁).x t)
    (h₂ : (foldInstance inst μ r₂).y = eval (foldInstance inst μ r₂).x t) :
    μ * (eval inst.x t)⁻¹ ≠ 1 ∧ (μ * (eval inst.x t)⁻¹) ^ (r₂ - r₁) = 1 := by
  refine ⟨?_, ?_⟩
  · intro hu
    exact hμ_ne (eq_of_mul_inv_eq_one hu)
  · have he₁ := eq_of_fold_dishonest inst t r₁ h₁
    have he₂ := eq_of_fold_dishonest inst t r₂ h₂
    have hpow : (μ * (eval inst.x t)⁻¹) ^ r₂ = (μ * (eval inst.x t)⁻¹) ^ r₁ :=
      mul_right_cancel (he₂.trans he₁.symm)
    have hsplit : (μ * (eval inst.x t)⁻¹) ^ (r₂ - r₁) * (μ * (eval inst.x t)⁻¹) ^ r₁ =
        1 * (μ * (eval inst.x t)⁻¹) ^ r₁ := by
      rw [← pow_add, Nat.sub_add_cancel hr.le, one_mul, hpow]
    exact mul_right_cancel hsplit

/-- Symmetric form of `halving_sound_dishonest_mid_extract` for any `r₁ ≠ r₂`, extracting
`u ^ Int.natAbs ((r₂ : ℤ) - r₁) = 1` with `u ≠ 1`. -/
theorem halving_sound_dishonest_mid_extract_ne (inst : VdfInstance G) (t : ℕ)
    {μ : G} (hμ_ne : μ ≠ eval inst.x t) {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂)
    (h₁ : (foldInstance inst μ r₁).y = eval (foldInstance inst μ r₁).x t)
    (h₂ : (foldInstance inst μ r₂).y = eval (foldInstance inst μ r₂).x t) :
    μ * (eval inst.x t)⁻¹ ≠ 1 ∧
      (μ * (eval inst.x t)⁻¹) ^ Int.natAbs ((r₂ : ℤ) - r₁) = 1 := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have ⟨hu, hpow⟩ := halving_sound_dishonest_mid_extract inst t hμ_ne hlt h₁ h₂
    have habs : Int.natAbs ((r₂ : ℤ) - r₁) = r₂ - r₁ := by omega
    rw [habs]
    exact ⟨hu, hpow⟩
  · have ⟨hu, hpow⟩ := halving_sound_dishonest_mid_extract inst t hμ_ne hgt h₂ h₁
    have habs : Int.natAbs ((r₂ : ℤ) - r₁) = r₁ - r₂ := by omega
    rw [habs]
    exact ⟨hu, hpow⟩

/-- **Combined single-step halving soundness**: given a false claim `inst.y ≠ eval inst.x (2 * t)`
and two challenges `r₁ < r₂` both making the folded claim hold for the same midpoint `μ`,
the midpoint MUST be dishonest (`μ ≠ eval inst.x t`) and `u := μ * (eval inst.x t)⁻¹` is a
nontrivial `(r₂ - r₁)`-th root of unity (`u ≠ 1` and `u ^ (r₂ - r₁) = 1`). -/
theorem halving_soundness (inst : VdfInstance G) (t : ℕ)
    (hy_ne : inst.y ≠ eval inst.x (2 * t)) {μ : G} {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    (h₁ : (foldInstance inst μ r₁).y = eval (foldInstance inst μ r₁).x t)
    (h₂ : (foldInstance inst μ r₂).y = eval (foldInstance inst μ r₂).x t) :
    μ ≠ eval inst.x t ∧
      μ * (eval inst.x t)⁻¹ ≠ 1 ∧ (μ * (eval inst.x t)⁻¹) ^ (r₂ - r₁) = 1 := by
  have hμ_ne : μ ≠ eval inst.x t := fun hμ => halving_sound_honest_mid inst t hy_ne hμ r₁ h₁
  exact ⟨hμ_ne, halving_sound_dishonest_mid_extract inst t hμ_ne hr h₁ h₂⟩

/-- **Multi-round soundness induction**: if `verify k inst r π` holds while `inst.y ≠ eval inst.x
(2 ^ k)`, then there exists a round `j : Fin k` whose entering claim is false (`y_j ≠ eval x_j
(2 ^ (k - j))`), whose submitted midpoint `π j` is dishonest (`π j ≠ eval x_j (2 ^ (k - 1 - j))`),
and whose folded instance becomes true (`y'_j = eval x'_j (2 ^ (k - 1 - j))`). -/
theorem exists_dishonest_round_of_verify (k : ℕ) (inst : VdfInstance G)
    (r : Fin k → ℕ) (π : Fin k → G)
    (hver : verify k inst r π) (hne : inst.y ≠ eval inst.x (2 ^ k)) :
    ∃ j : Fin k,
      (stepInstance k inst r π j.castSucc).y ≠
          eval (stepInstance k inst r π j.castSucc).x (2 ^ (k - j.val)) ∧
        π j ≠ eval (stepInstance k inst r π j.castSucc).x (2 ^ (k - 1 - j.val)) ∧
        (foldInstance (stepInstance k inst r π j.castSucc) (π j) (r j)).y =
          eval (foldInstance (stepInstance k inst r π j.castSucc) (π j) (r j)).x
            (2 ^ (k - 1 - j.val)) := by
  induction k generalizing inst with
  | zero =>
      rw [verify, ← eval_pow_zero] at hver
      exact absurd hver hne
  | succ k ih =>
      rw [verify] at hver
      by_cases hfold :
          (foldInstance inst (π 0) (r 0)).y = eval (foldInstance inst (π 0) (r 0)).x (2 ^ k)
      · refine ⟨0, ?_, ?_, ?_⟩
        · simpa [stepInstance_zero] using hne
        · have hne' : inst.y ≠ eval inst.x (2 * 2 ^ k) := by
            rwa [← Nat.pow_succ']
          rw [Fin.castSucc_zero, stepInstance_zero]
          intro hμ
          exact halving_sound_honest_mid inst (2 ^ k) hne' hμ (r 0) hfold
        · simpa [stepInstance_zero] using hfold
      · obtain ⟨j', hj₁, hj₂, hj₃⟩ :=
          ih (foldInstance inst (π 0) (r 0)) (Fin.tail r) (Fin.tail π) hver hfold
        have hstep : stepInstance (k + 1) inst r π j'.succ.castSucc =
            stepInstance k (foldInstance inst (π 0) (r 0)) (Fin.tail r) (Fin.tail π)
              j'.castSucc :=
          rfl
        have hexp : k + 1 - 1 - j'.succ.val = k - 1 - j'.val := by
          simp only [Fin.val_succ]
          omega
        refine ⟨j'.succ, ?_, ?_, ?_⟩
        · rw [hstep]
          simpa [Nat.succ_sub_succ] using hj₁
        · rw [hstep, hexp]
          exact hj₂
        · rw [hstep, hexp]
          exact hj₃

/-- **Multi-round low-order extraction from a round fork**: given an accepting verification
`verify k inst r π` for a false claim `inst.y ≠ eval inst.x (2 ^ k)`, locate a dishonest round
`j : Fin k` via `exists_dishonest_round_of_verify`; any second challenge `r' ≠ r j` making the
folded claim at `(stepInstance k inst r π j.castSucc, π j)` hold extracts a nontrivial element
`u := π j * (eval inst_j.x (2 ^ (k - 1 - j)))⁻¹ ≠ 1` with `u ^ Int.natAbs ((r' : ℤ) - r j) = 1`.
In a finite group `G`, `1 < orderOf u` and `orderOf u ∣ Int.natAbs ((r' : ℤ) - r j)`. -/
theorem exists_lowOrder_of_fork (k : ℕ) (inst : VdfInstance G)
    (r : Fin k → ℕ) (π : Fin k → G)
    (hver : verify k inst r π) (hne : inst.y ≠ eval inst.x (2 ^ k)) :
    ∃ j : Fin k,
      let instJ := stepInstance k inst r π j.castSucc
      let u := π j * (eval instJ.x (2 ^ (k - 1 - j.val)))⁻¹
      u ≠ 1 ∧
        ∀ r' : ℕ, r' ≠ r j →
          (foldInstance instJ (π j) r').y = eval (foldInstance instJ (π j) r').x
            (2 ^ (k - 1 - j.val)) →
          u ^ Int.natAbs ((r' : ℤ) - r j) = 1 := by
  obtain ⟨j, _, hμ_ne, hfold⟩ := exists_dishonest_round_of_verify k inst r π hver hne
  refine ⟨j, ?_, ?_⟩
  · exact fun hu => hμ_ne (eq_of_mul_inv_eq_one hu)
  · intro r' hr' hfold'
    exact (halving_sound_dishonest_mid_extract_ne (stepInstance k inst r π j.castSucc)
      (2 ^ (k - 1 - j.val)) hμ_ne hr'.symm hfold hfold').right

/-- Finite-group order corollary: any nontrivial `u ≠ 1` with `u ^ d = 1` satisfies `1 < orderOf u`
and `orderOf u ∣ d`. -/
theorem one_lt_orderOf_and_dvd_of_pow_eq_one [Finite G] {u : G} {d : ℕ}
    (hu : u ≠ 1) (hd : u ^ d = 1) :
    1 < orderOf u ∧ orderOf u ∣ d := by
  have hdvd : orderOf u ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hd
  have hne1 : orderOf u ≠ 1 := mt orderOf_eq_one_iff.mp hu
  have hpos : 0 < orderOf u := orderOf_pos u
  exact ⟨Nat.lt_of_le_of_ne hpos hne1.symm, hdvd⟩

/-- If `d` is coprime to `Fintype.card G`, no nontrivial `d`-th root of unity exists in `G`, so
no single-step halving fork with challenge gap `d` can succeed on a false claim. -/
theorem eq_one_of_pow_eq_one_of_coprime [Fintype G] {u : G} {d : ℕ}
    (hcop : Nat.Coprime d (Fintype.card G)) (hd : u ^ d = 1) :
    u = 1 := by
  have hdvd : orderOf u ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hd
  have hcard : orderOf u ∣ Fintype.card G := orderOf_dvd_card
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hdvd hcard))

end Protocol

end Cslib.Crypto.Protocols.PietrzakVDF
