/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ThresholdRSA
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic

/-!
# Concrete security for practical threshold RSA signatures

This module wraps `CslibFrontier.Crypto.Protocols.ThresholdRSA` in concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` security games, reductions, and exact `= 1`
threshold-exceedance and invalid-share attacks:

* **Integer-lifted threshold sharing (`thresholdPoly`, `thresholdPolyLift`)**: degree-`≤ t`
  random polynomials over `ZMod m` lifted to `Polynomial ℤ`, proving degree bounds
  (`thresholdPolyLift_degree_le`), evaluation mod-`m` congruence (`eval_thresholdPolyLift_zmod`,
  `thresholdPolyLift_eval_add_shift_modEq`), and exact `t`-coalition vanishing polynomial shifts
  (`shiftPoly`, `shiftPoly_eval_zero`, `shiftPoly_eval_mem`).
* **`t`-party partial-signature & share privacy (`Game.IndistinguishableWithin`)**: for any
  coalition `C` of size `≤ t` whose interpolation nodes `(j.val + 1)` are invertible mod `m`,
  both Shoup `2Δ`-scaled partial signatures (`shoupPartialSigPrivacy_indistinguishableWithin`,
  for `2 ≤ n` and `x ^ (4 * m) = 1`) and single-`Δ` shares
  (`singleDeltaSharePrivacy_indistinguishableWithin`, for `x ^ m = 1`) have exact `0`
  distinguishing advantage across arbitrary resource predicates `Within`.
* **Root-extraction unforgeability reductions (`Game.SuccWithin`)**: any adversary producing a
  combined signature satisfying `w ^ e = x ^ c` (either directly or from partial signatures via
  `combineShoup` / `combineSingleDelta`) reduces with exact `1`-for-`1` success probability via
  `extractSig` (`succWithin_combinedForge_of_rootInversion`,
  `succWithin_shoupCoalitionForge_of_rootInversion`,
  `succWithin_singleDeltaCoalitionForge_of_rootInversion`) whenever `Nat.Coprime e c`.
* **Threshold-exceedance (`t + 1`) and corrupted-share attacks**: explicit attackers on any
  coalition `S` with `t < S.card` recover `d` (`lagrangeThresholdDistinguisher`, advantage `= 1`),
  forge valid `e`-th roots over `(ZMod N)ˣ` (`shoupThresholdForger`, probability `= 1`),
  and break Shoup's `w ^ e = x ^ (4 * (n!)^2)` check when a single share is multiplicatively
  corrupted (`corruptShareAttacker`) with `err ^ (2 * lagrangeInt n S i₀ * e) ≠ 1`.

Notice this module stays in the fixed-group concrete `Within` setting matching
`CslibFrontier.Crypto.Protocols.ThresholdRSA` and makes no machine-clock claims.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.ThresholdRSA

open Cslib.Probability
open scoped ENNReal NNReal

section PolynomialSharing

private theorem eval_sum_eq {R ι : Type*} [CommSemiring R] (x : R) (s : Finset ι)
    (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem coeff_sum_eq {R ι : Type*} [Semiring R] (k : ℕ) (s : Finset ι)
    (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Degree-`≤ t` secret-sharing polynomial over `ZMod m` with constant term `d` and random
higher-degree coefficients `a : Fin t → ZMod m`. -/
noncomputable def thresholdPoly (m t : ℕ) (d : ZMod m) (a : Fin t → ZMod m) :
    Polynomial (ZMod m) :=
  Polynomial.C d + ∑ k : Fin t, Polynomial.C (a k) * Polynomial.X ^ (k.val + 1)

/-- Integer lift of `thresholdPoly` preserving evaluations modulo `m` and degree `≤ t`. -/
noncomputable def thresholdPolyLift {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) : Polynomial ℤ :=
  Polynomial.C (d.val : ℤ) +
    ∑ k : Fin t, Polynomial.C ((a k).val : ℤ) * Polynomial.X ^ (k.val + 1)

@[simp]
theorem thresholdPolyLift_eval_zero {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPolyLift d a).eval 0 = (d.val : ℤ) := by
  simp [thresholdPolyLift, eval_sum_eq]

@[simp]
theorem thresholdPoly_eval_zero {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPoly m t d a).eval 0 = d := by
  simp [thresholdPoly, eval_sum_eq]

theorem thresholdPolyLift_modEq {m t : ℕ} [NeZero m] (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPolyLift d a).eval 0 ≡ (d.val : ℤ) [ZMOD m] := by
  simp [Int.ModEq.refl]

theorem thresholdPolyLift_degree_le {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPolyLift d a).degree ≤ t := by
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.degree_C_le.trans (Nat.cast_nonneg _)
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (Nat.cast_le.mpr (by omega))

theorem thresholdPolyLift_degree_lt {m t : ℕ} {α : Type*} {S : Finset α}
    (htS : t < S.card) (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPolyLift d a).degree < S.card :=
  (thresholdPolyLift_degree_le d a).trans_lt (Nat.cast_lt.mpr htS)

theorem thresholdPoly_coeff_succ {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) (k : Fin t) :
    (thresholdPoly m t d a).coeff (k.val + 1) = a k := by
  simp only [thresholdPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, coeff_sum_eq,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    split_ifs with h
    · exact absurd (Fin.ext (by omega)) hjk
    · rfl
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

theorem eval_thresholdPolyLift_zmod {m t : ℕ} [NeZero m] (d : ZMod m) (a : Fin t → ZMod m)
    (x : ℤ) :
    ((Polynomial.eval x (thresholdPolyLift d a) : ℤ) : ZMod m) =
      (thresholdPoly m t d a).eval (x : ZMod m) := by
  simp only [thresholdPolyLift, thresholdPoly, Polynomial.eval_add, Polynomial.eval_C,
    eval_sum_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    ZMod.natCast_zmod_val]

theorem shoup_partialSig_congr_mod {n m : ℕ} {G : Type*} [CommGroup G] (hn : 2 ≤ n) {x : G}
    (hx : x ^ (4 * m) = 1) {s₁ s₂ : ℤ} (hmod : s₁ ≡ s₂ [ZMOD m]) :
    partialSigShoup n x s₁ = partialSigShoup n x s₂ := by
  have h2dvd : 2 ∣ Nat.factorial n := by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2) hn
    exact ⟨k, hk⟩
  rcases h2dvd with ⟨q, hq⟩
  have hdiv : (4 * m : ℤ) ∣ 2 * (Nat.factorial n : ℤ) * (s₁ - s₂) := by
    rw [Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨k, hk⟩
    refine ⟨q * (-k), ?_⟩
    have hqZ : (Nat.factorial n : ℤ) = 2 * q := by exact_mod_cast hq
    have hksub : s₁ - s₂ = (m : ℤ) * (-k) := by linarith
    calc 2 * (Nat.factorial n : ℤ) * (s₁ - s₂)
        = 2 * (2 * q) * ((m : ℤ) * (-k)) := by rw [hqZ, hksub]
      _ = (4 * m : ℤ) * (q * -k) := by ring
  have hpow : (2 * (Nat.factorial n : ℤ) * s₁) ≡ (2 * (Nat.factorial n : ℤ) * s₂)
      [ZMOD ((4 * m : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hdivZ : ((4 * m : ℕ) : ℤ) ∣ 2 * (Nat.factorial n : ℤ) * (s₁ - s₂) := by
      exact_mod_cast hdiv
    have hneg : 2 * (Nat.factorial n : ℤ) * s₂ - 2 * (Nat.factorial n : ℤ) * s₁ =
        -(2 * (Nat.factorial n : ℤ) * (s₁ - s₂)) := by ring
    rw [hneg]
    exact hdivZ.neg_right
  exact zpow_eq_zpow_iff_modEq.mpr
    (hpow.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)))

theorem singleDelta_share_congr_mod {m : ℕ} {G : Type*} [CommGroup G] {x : G} (hx : x ^ m = 1)
    {s₁ s₂ : ℤ} (hmod : s₁ ≡ s₂ [ZMOD m]) :
    x ^ s₁ = x ^ s₂ :=
  zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)))

end PolynomialSharing

section CoalitionVanishingShift

/-- Polynomial `δ * ∏ j ∈ C, (1 - inv j * X)` over `ZMod m`, vanishing at `j.val + 1` for all
`j ∈ C` and evaluating to `δ` at `0` whenever `inv j * ((j.val : ZMod m) + 1) = 1`. -/
noncomputable def shiftPoly {m n : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m) (δ : ZMod m) :
    Polynomial (ZMod m) :=
  Polynomial.C δ * ∏ j ∈ C, (1 - Polynomial.C (inv j) * Polynomial.X)

@[simp]
theorem shiftPoly_eval_zero {m n : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m) (δ : ZMod m) :
    (shiftPoly C inv δ).eval 0 = δ := by
  simp [shiftPoly, Polynomial.eval_prod]

theorem shiftPoly_eval_mem {m n : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (hinv : ∀ j ∈ C, inv j * ((j.val : ZMod m) + 1) = 1) (δ : ZMod m) {j : Fin n} (hj : j ∈ C) :
    (shiftPoly C inv δ).eval ((j.val : ZMod m) + 1) = 0 := by
  simp only [shiftPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hj ?_)
  simp [hinv j hj]

theorem shiftPoly_natDegree_le {m n : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m) (δ : ZMod m) :
    (shiftPoly C inv δ).natDegree ≤ C.card := by
  have hterm : ∀ j ∈ C, (1 - Polynomial.C (inv j) * Polynomial.X).natDegree ≤ 1 := fun j _ =>
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le (inv j) Polynomial.X).trans Polynomial.natDegree_X_le))
  exact (Polynomial.natDegree_C_mul_le δ _).trans
    ((Polynomial.natDegree_prod_le C _).trans ((Finset.sum_le_sum hterm).trans (by simp)))

theorem shiftPoly_eq_thresholdPoly {m n t : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (δ : ZMod m) (hC : C.card ≤ t) :
    shiftPoly C inv δ =
      thresholdPoly m t δ (fun k => (shiftPoly C inv δ).coeff (k.val + 1)) := by
  ext k
  cases k with
  | zero =>
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
      shiftPoly_eval_zero, thresholdPoly_eval_zero]
  | succ i =>
    by_cases hi : i < t
    · rw [thresholdPoly_coeff_succ (d := δ) (a := fun k => (shiftPoly C inv δ).coeff (k.val + 1))
        ⟨i, hi⟩]
    · have hgt : (shiftPoly C inv δ).natDegree < i + 1 :=
        (shiftPoly_natDegree_le C inv δ).trans_lt (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp only [thresholdPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        coeff_sum_eq, Polynomial.coeff_C_mul_X_pow]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      split_ifs with h
      · exact absurd h (fun heq => hi (by have := j.isLt; omega))
      · rfl

theorem thresholdPoly_add_shift {m n t : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (d₀ d₁ : ZMod m) (a : Fin t → ZMod m) (hC : C.card ≤ t) :
    thresholdPoly m t d₁ (fun k => a k + (shiftPoly C inv (d₁ - d₀)).coeff (k.val + 1)) =
      thresholdPoly m t d₀ a + shiftPoly C inv (d₁ - d₀) := by
  conv_rhs => rw [shiftPoly_eq_thresholdPoly C inv (d₁ - d₀) hC]
  dsimp only [thresholdPoly]
  rw [add_add_add_comm, ← Polynomial.C_add, show d₀ + (d₁ - d₀) = d₁ by ring,
    ← Finset.sum_add_distrib]
  refine congrArg (Polynomial.C d₁ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [Polynomial.C_add, add_mul]

theorem thresholdPolyLift_eval_add_shift_modEq {m n t : ℕ} [NeZero m]
    (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (hinv : ∀ j ∈ C, inv j * ((j.val : ZMod m) + 1) = 1) (hC : C.card ≤ t)
    (d₀ d₁ : ZMod m) (a : Fin t → ZMod m) {j : Fin n} (hj : j ∈ C) :
    (thresholdPolyLift d₁ (fun k => a k + (shiftPoly C inv (d₁ - d₀)).coeff (k.val + 1))).eval
        ((j.val : ℤ) + 1) ≡
      (thresholdPolyLift d₀ a).eval ((j.val : ℤ) + 1) [ZMOD m] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  rw [eval_thresholdPolyLift_zmod, eval_thresholdPolyLift_zmod]
  rw [thresholdPoly_add_shift C inv d₀ d₁ a hC, Polynomial.eval_add]
  have hcast : (((j.val : ℤ) + 1 : ℤ) : ZMod m) = (j.val : ZMod m) + 1 := by push_cast; rfl
  rw [hcast, shiftPoly_eval_mem C inv hinv (d₁ - d₀) hj, add_zero]

theorem exists_inv_of_coprime {m n : ℕ} (C : Finset (Fin n))
    (hcop : ∀ j ∈ C, Nat.Coprime (j.val + 1) m) :
    ∃ inv : Fin n → ZMod m, ∀ j ∈ C, inv j * ((j.val : ZMod m) + 1) = 1 := by
  classical
  refine ⟨fun j =>
    if hj : j ∈ C then (↑((ZMod.unitOfCoprime (j.val + 1) (hcop j hj))⁻¹) : ZMod m)
    else 0, ?_⟩
  intro j hj
  dsimp only
  split_ifs
  have hval : ((ZMod.unitOfCoprime (j.val + 1) (hcop j hj) : (ZMod m)ˣ) : ZMod m) =
      (j.val : ZMod m) + 1 := by
    simp [ZMod.coe_unitOfCoprime]
  rw [← hval, ← Units.val_mul, inv_mul_cancel, Units.val_one]

end CoalitionVanishingShift

section ConcretePrivacyAndUnforgeability

/-- Shoup `2Δ`-scaled partial signatures observed by coalition `C` for polynomial `(d, a)`. -/
noncomputable def shoupCoalitionShares {m n t : ℕ} {G : Type*} [CommGroup G]
    (x : G) (d : ZMod m) (a : Fin t → ZMod m) (C : Finset (Fin n)) : (j : C) → G :=
  fun j => partialSigShoup n x ((thresholdPolyLift d a).eval ((Fin.val (Subtype.val j) : ℤ) + 1))

/-- Single-`Δ` partial shares observed by coalition `C` for polynomial `(d, a)`. -/
noncomputable def singleDeltaCoalitionShares {m n t : ℕ} {G : Type*} [CommGroup G]
    (x : G) (d : ZMod m) (a : Fin t → ZMod m) (C : Finset (Fin n)) : (j : C) → G :=
  fun j => x ^ (thresholdPolyLift d a).eval ((Fin.val (Subtype.val j) : ℤ) + 1)

/-- Integer polynomial shares observed by coalition `C` for polynomial `(d, a)`. -/
noncomputable def intCoalitionShares {m n t : ℕ}
    (d : ZMod m) (a : Fin t → ZMod m) (C : Finset (Fin n)) : (j : C) → ℤ :=
  fun j => (thresholdPolyLift d a).eval ((Fin.val (Subtype.val j) : ℤ) + 1)

/-- Shoup `2Δ` coalition partial-signature privacy game over uniform `(Fin t → ZMod m)`
polynomials. -/
noncomputable def shoupPartialSigPrivacyGame
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k)))
    (d : ∀ k, ZMod (m k))
    (D : ∀ k, ((j : C k) → G k) → ProbComp Bool) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
    ProbComp.eval (D k (shoupCoalitionShares (x k) (d k) a (C k)))

/-- Single-`Δ` coalition share privacy game over uniform `(Fin t → ZMod m)` polynomials. -/
noncomputable def singleDeltaSharePrivacyGame
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k)))
    (d : ∀ k, ZMod (m k))
    (D : ∀ k, ((j : C k) → G k) → ProbComp Bool) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
    ProbComp.eval (D k (singleDeltaCoalitionShares (x k) (d k) a (C k)))

/-- Plain integer coalition share privacy game over uniform `(Fin t → ZMod m)` polynomials. -/
noncomputable def intSharePrivacyGame
    {m n t : ℕ → ℕ} [∀ k, NeZero (m k)]
    (C : ∀ k, Finset (Fin (n k))) (d : ∀ k, ZMod (m k))
    (D : ∀ k, ((j : C k) → ℤ) → ProbComp Bool) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
    ProbComp.eval (D k (intCoalitionShares (d k) a (C k)))

private theorem coalitionPrivacy_indistinguishableWithin_of_congr
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, NeZero (m k)]
    (C : ∀ k, Finset (Fin (n k))) (hC : ∀ k, (C k).card ≤ t k)
    (hcop : ∀ k, ∀ j ∈ C k, Nat.Coprime (j.val + 1) (m k))
    (shares : ∀ k, ZMod (m k) → (Fin (t k) → ZMod (m k)) → (j : C k) → G k)
    (hcongr : ∀ k (d₀ d₁ : ZMod (m k)) (a₀ a₁ : Fin (t k) → ZMod (m k)),
      (∀ j ∈ C k,
        (thresholdPolyLift d₁ a₁).eval ((j.val : ℤ) + 1) ≡
          (thresholdPolyLift d₀ a₀).eval ((j.val : ℤ) + 1) [ZMOD m k]) →
      shares k d₀ a₀ = shares k d₁ a₁)
    (d₀ d₁ : ∀ k, ZMod (m k))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, ((j : C k) → G k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D k => (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₀ k) a)))
      (fun D k => (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₁ k) a)))
      Within (fun _ _ => 0) := by
  intro k _ D _
  obtain ⟨inv, hinv⟩ := exists_inv_of_coprime (C k) (hcop k)
  let δ : Fin (t k) → ZMod (m k) := fun i =>
    (shiftPoly (C k) inv (d₁ k - d₀ k)).coeff (i.val + 1)
  have hdist :
      ((PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₀ k) a))) =
      ((PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₁ k) a))) := by
    conv_rhs =>
      rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight δ), PMF.bind_map,
        show (fun a => ProbComp.eval (D k (shares k (d₁ k) a))) ∘ (Equiv.addRight δ) =
          fun a => ProbComp.eval (D k (shares k (d₁ k) (a + δ))) from rfl]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun a => ?_)
    have hEq : shares k (d₀ k) a = shares k (d₁ k) (a + δ) :=
      hcongr k (d₀ k) (d₁ k) a (a + δ) fun j hj =>
        thresholdPolyLift_eval_add_shift_modEq (C k) inv hinv (hC k) (d₀ k) (d₁ k) a hj
    rw [hEq]
  dsimp only
  rw [hdist, Game.advantage_self]

/-- **Concrete `t`-party Shoup partial-signature privacy (`Game.IndistinguishableWithin`, error
`0`)**: for any resource predicate `Within`, if `2 ≤ n k`, `(x k) ^ (4 * m k) = 1`,
`(C k).card ≤ t k`, and every node `(j.val + 1)` in `C k` is coprime to `m k`, Shoup partial
signatures reveal zero information about `d`. -/
theorem shoupPartialSigPrivacy_indistinguishableWithin
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k))
    (hn : ∀ k, 2 ≤ n k) (hx : ∀ k, (x k) ^ (4 * m k) = 1) (hC : ∀ k, (C k).card ≤ t k)
    (hcop : ∀ k, ∀ j ∈ C k, Nat.Coprime (j.val + 1) (m k))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, ((j : C k) → G k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (shoupPartialSigPrivacyGame (t := t) x C d₀)
      (shoupPartialSigPrivacyGame (t := t) x C d₁)
      Within (fun _ _ => 0) :=
  coalitionPrivacy_indistinguishableWithin_of_congr C hC hcop
    (fun k d a => shoupCoalitionShares (x k) d a (C k))
    (fun k _ _ _ _ hmod => funext fun j =>
      shoup_partialSig_congr_mod (hn k) (hx k) (hmod j.val j.property).symm)
    d₀ d₁ Within

/-- **Concrete `t`-party single-`Δ` share privacy (`Game.IndistinguishableWithin`, error `0`)**:
when `(x k) ^ (m k) = 1`, `(C k).card ≤ t k`, and every node in `C k` is coprime to `m k`,
single-`Δ` coalition shares reveal zero information about `d` over arbitrary `Within`. -/
theorem singleDeltaSharePrivacy_indistinguishableWithin
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k))
    (hx : ∀ k, (x k) ^ m k = 1) (hC : ∀ k, (C k).card ≤ t k)
    (hcop : ∀ k, ∀ j ∈ C k, Nat.Coprime (j.val + 1) (m k))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, ((j : C k) → G k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (singleDeltaSharePrivacyGame (t := t) x C d₀)
      (singleDeltaSharePrivacyGame (t := t) x C d₁)
      Within (fun _ _ => 0) :=
  coalitionPrivacy_indistinguishableWithin_of_congr C hC hcop
    (fun k d a => singleDeltaCoalitionShares (x k) d a (C k))
    (fun k _ _ _ _ hmod => funext fun j =>
      singleDelta_share_congr_mod (hx k) (hmod j.val j.property).symm)
    d₀ d₁ Within

/-- Generic `e`-th-root inversion game over a challenge distribution `xGen`. -/
noncomputable def rootInversionGame {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    (xGen : ∀ k, PMF (G k)) (e : ℕ → ℕ)
    (A : ∀ k, G k → ProbComp (G k)) (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (ProbComp.eval (A k x)).map fun y => decide (y ^ e k = x)

/-- Combined threshold-RSA forgery game asking for `w` satisfying `w ^ e = x ^ c`. -/
noncomputable def combinedForgeGame {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    (xGen : ∀ k, PMF (G k)) (e c : ℕ → ℕ)
    (A : ∀ k, G k → ProbComp (G k)) (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (ProbComp.eval (A k x)).map fun w => decide (w ^ e k = x ^ c k)

/-- Partial-signature Shoup forgery game asking for coalition shares whose `combineShoup` satisfies
`w ^ e = x ^ (4 * (n!)^2)`. -/
noncomputable def shoupCoalitionForgeGame {G : ℕ → Type*} [∀ k, CommGroup (G k)]
    [∀ k, DecidableEq (G k)] (xGen : ∀ k, PMF (G k)) (e n : ℕ → ℕ)
    (S : ∀ k, Finset (Fin (n k)))
    (A : ∀ k, G k → ProbComp (Fin (n k) → G k)) (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (ProbComp.eval (A k x)).map fun sigs =>
      decide ((combineShoup (n k) (S k) sigs) ^ e k = x ^ (4 * (Nat.factorial (n k)) ^ 2))

/-- Partial-signature single-`Δ` forgery game asking for coalition shares whose `combineSingleDelta`
satisfies `w ^ e = x ^ (n!)`. -/
noncomputable def singleDeltaCoalitionForgeGame {G : ℕ → Type*} [∀ k, CommGroup (G k)]
    [∀ k, DecidableEq (G k)] (xGen : ∀ k, PMF (G k)) (e n : ℕ → ℕ)
    (S : ∀ k, Finset (Fin (n k)))
    (A : ∀ k, G k → ProbComp (Fin (n k) → G k)) (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (ProbComp.eval (A k x)).map fun sigs =>
      decide ((combineSingleDelta (n k) (S k) sigs) ^ e k = x ^ Nat.factorial (n k))

/-- Reduction extracting an `e`-th root from any combined signature `w` via `extractSig`. -/
def combinedToRootAdversary {G : ℕ → Type*} [∀ k, CommGroup (G k)] (e c : ℕ → ℕ)
    (A : ∀ k, G k → ProbComp (G k)) : ∀ k, G k → ProbComp (G k) :=
  fun k x => (fun w => extractSig (e k) (c k) w x) <$> A k x

/-- Reduction extracting an `e`-th root from Shoup partial signatures via `combineShoup` and
`extractSig`. -/
def shoupCoalitionToRootAdversary {G : ℕ → Type*} [∀ k, CommGroup (G k)] (e n : ℕ → ℕ)
    (S : ∀ k, Finset (Fin (n k))) (A : ∀ k, G k → ProbComp (Fin (n k) → G k)) :
    ∀ k, G k → ProbComp (G k) :=
  fun k x => (fun sigs =>
    extractSig (e k) (4 * (Nat.factorial (n k)) ^ 2) (combineShoup (n k) (S k) sigs) x) <$> A k x

/-- Reduction extracting an `e`-th root from single-`Δ` partial signatures via `combineSingleDelta`
and `extractSig`. -/
def singleDeltaCoalitionToRootAdversary {G : ℕ → Type*} [∀ k, CommGroup (G k)] (e n : ℕ → ℕ)
    (S : ∀ k, Finset (Fin (n k))) (A : ∀ k, G k → ProbComp (Fin (n k) → G k)) :
    ∀ k, G k → ProbComp (G k) :=
  fun k x => (fun sigs =>
    extractSig (e k) (Nat.factorial (n k)) (combineSingleDelta (n k) (S k) sigs) x) <$> A k x

private theorem succWithin_mapOutput_of_rootInversion.{u}
    {G Out : ℕ → Type u} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    {xGen : ∀ k, PMF (G k)} {e c : ℕ → ℕ} (hc : ∀ k, Nat.Coprime (e k) (c k))
    (comb : ∀ k, Out k → G k)
    {SourceRes TargetRes : Type*}
    {SourceWithin : ℕ → SourceRes → (∀ k, G k → ProbComp (G k)) → Prop}
    {TargetWithin : ℕ → TargetRes → (∀ k, G k → ProbComp (Out k)) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsrc : Game.SuccWithin (rootInversionGame xGen e) SourceWithin ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, TargetWithin k r A →
      SourceWithin k (mapRes k r)
        (fun k x => (fun o => extractSig (e k) (c k) (comb k o) x) <$> A k x)) :
    Game.SuccWithin
      (fun A k => (xGen k).bind fun x =>
        (ProbComp.eval (A k x)).map fun o => decide ((comb k o) ^ e k = x ^ c k))
      TargetWithin (fun k r => ε k (mapRes k r)) := by
  refine (Game.SuccWithin.of_reduction hsrc
    (fun A k x => (fun o => extractSig (e k) (c k) (comb k o) x) <$> A k x) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun k _ A _ => ?_).mono fun _ _ => by simp
  rw [one_mul, add_zero]
  refine Game.succProbability_mono ?_
  simp only [rootInversionGame, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun o _ => ?_
  dsimp only [Function.comp_def]
  by_cases ho : comb k o ^ e k = x ^ c k
  · simp [ho, PMF.pure_apply, extractSig_pow_e ho (hc k)]
  · simp [ho, PMF.pure_apply]

/-- **Concrete `Game.SuccWithin` unforgeability transfer (`w ^ e = x ^ c` → `y ^ e = x`)**:
over arbitrary source/target resource predicates and reduction resource map `mapRes`. -/
theorem succWithin_combinedForge_of_rootInversion
    {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    {xGen : ∀ k, PMF (G k)} {e c : ℕ → ℕ} (hc : ∀ k, Nat.Coprime (e k) (c k))
    {SourceRes TargetRes : Type*}
    {SourceWithin : ℕ → SourceRes → (∀ k, G k → ProbComp (G k)) → Prop}
    {TargetWithin : ℕ → TargetRes → (∀ k, G k → ProbComp (G k)) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsrc : Game.SuccWithin (rootInversionGame xGen e) SourceWithin ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, TargetWithin k r A →
      SourceWithin k (mapRes k r) (combinedToRootAdversary e c A)) :
    Game.SuccWithin (combinedForgeGame xGen e c) TargetWithin (fun k r => ε k (mapRes k r)) :=
  succWithin_mapOutput_of_rootInversion hc (fun _ w => w) hsrc mapRes hwithin

/-- **Concrete Shoup coalition unforgeability transfer to `e`-th root inversion**. -/
theorem succWithin_shoupCoalitionForge_of_rootInversion
    {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    {xGen : ∀ k, PMF (G k)} {e n : ℕ → ℕ} {S : ∀ k, Finset (Fin (n k))}
    (hc : ∀ k, Nat.Coprime (e k) (4 * (Nat.factorial (n k)) ^ 2))
    {SourceRes TargetRes : Type*}
    {SourceWithin : ℕ → SourceRes → (∀ k, G k → ProbComp (G k)) → Prop}
    {TargetWithin : ℕ → TargetRes → (∀ k, G k → ProbComp (Fin (n k) → G k)) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsrc : Game.SuccWithin (rootInversionGame xGen e) SourceWithin ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, TargetWithin k r A →
      SourceWithin k (mapRes k r) (shoupCoalitionToRootAdversary e n S A)) :
    Game.SuccWithin (shoupCoalitionForgeGame xGen e n S) TargetWithin
      (fun k r => ε k (mapRes k r)) :=
  succWithin_mapOutput_of_rootInversion hc (fun k => combineShoup (n k) (S k)) hsrc mapRes hwithin

/-- **Concrete single-`Δ` coalition unforgeability transfer to `e`-th root inversion**. -/
theorem succWithin_singleDeltaCoalitionForge_of_rootInversion
    {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    {xGen : ∀ k, PMF (G k)} {e n : ℕ → ℕ} {S : ∀ k, Finset (Fin (n k))}
    (hc : ∀ k, Nat.Coprime (e k) (Nat.factorial (n k)))
    {SourceRes TargetRes : Type*}
    {SourceWithin : ℕ → SourceRes → (∀ k, G k → ProbComp (G k)) → Prop}
    {TargetWithin : ℕ → TargetRes → (∀ k, G k → ProbComp (Fin (n k) → G k)) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsrc : Game.SuccWithin (rootInversionGame xGen e) SourceWithin ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, TargetWithin k r A →
      SourceWithin k (mapRes k r) (singleDeltaCoalitionToRootAdversary e n S A)) :
    Game.SuccWithin (singleDeltaCoalitionForgeGame xGen e n S) TargetWithin
      (fun k r => ε k (mapRes k r)) :=
  succWithin_mapOutput_of_rootInversion hc (fun k => combineSingleDelta (n k) (S k))
    hsrc mapRes hwithin

end ConcretePrivacyAndUnforgeability

section HonestExtractionAndThresholdExceedance

/-- Game testing whether an adversary selecting a coalition `S` (accepted when `t k < S.card`)
causes Shoup `combineShoup` + `extractSig` over `(ZMod (N k))ˣ` to fail producing `y ^ e = x`. -/
noncomputable def shoupCoalitionSelectFailGame
    {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (dShare : ∀ k, ZMod (m k))
    (A : ∀ k, (ZMod (N k))ˣ → ProbComp (Finset (Fin (n k)))) (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
      (ProbComp.eval (A k x)).map fun S =>
        let sigs := fun i : Fin (n k) =>
          partialSigShoup (n k) x ((thresholdPolyLift (dShare k) a).eval ((i.val : ℤ) + 1))
        let w := combineShoup (n k) S sigs
        let y := extractSig (e k) (4 * (Nat.factorial (n k)) ^ 2) w x
        decide (t k < S.card ∧ y ^ e k ≠ x)

/-- **Concrete `0`-error Shoup reconstruction soundness (`Game.SuccWithin`, error `0`)**: over
`(ZMod (N k))ˣ`, every adversary selecting an authorized coalition `S` (`t k < S.card`) under
valid Shoup parameters succeeds with failure probability `0` over arbitrary `Within`. -/
theorem shoupCoalitionSelectFail_succWithin
    {N m t n e d : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (dShare : ∀ k, ZMod (m k))
    (hm : ∀ k, (N k).totient ∣ 4 * m k)
    (hed : ∀ k, e k * d k ≡ 1 [MOD m k])
    (he : ∀ k, Nat.Coprime (e k) (4 * (Nat.factorial (n k)) ^ 2))
    (hsec : ∀ k, (dShare k).val ≡ d k [MOD m k])
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, (ZMod (N k))ˣ → ProbComp (Finset (Fin (n k)))) → Prop) :
    Game.SuccWithin (shoupCoalitionSelectFailGame (t := t) (e := e) xGen dShare)
      Within (fun _ _ => 0) := by
  intro k _ A _
  have hzero : shoupCoalitionSelectFailGame (t := t) (e := e) xGen dShare A k =
      PMF.pure false := by
    dsimp only [shoupCoalitionSelectFailGame]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun S _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    exact congrArg PMF.pure (decide_eq_false_iff_not.mpr fun ⟨htS, hne⟩ =>
      hne (thresholdRSA_shoup_zmodUnits (hm k) (hed k) (he k) x
        (thresholdPolyLift_degree_lt htS (dShare k) a) (by
          rw [thresholdPolyLift_eval_zero]
          exact Int.natCast_modEq_iff.mpr (hsec k))))
  rw [hzero]
  simp [Game.succProbability]

/-- Recover `d : ZMod m` from integer coalition shares on `S` when `t < S.card` and
`Nat.Coprime (Nat.factorial n) m`. -/
def lagrangeRecoverSecret {m n : ℕ} (hcop : Nat.Coprime (Nat.factorial n) m)
    (S : Finset (Fin n)) (shares : (j : S) → ℤ) : ZMod m :=
  let sumZ : ZMod m := ∑ j : S, (lagrangeInt n S j.val : ZMod m) * (shares j : ZMod m)
  sumZ * (↑((ZMod.unitOfCoprime (Nat.factorial n) hcop)⁻¹) : ZMod m)

theorem lagrangeRecoverSecret_eq {m n t : ℕ} [NeZero m]
    (hcop : Nat.Coprime (Nat.factorial n) m)
    {S : Finset (Fin n)} (htS : t < S.card) (d : ZMod m) (a : Fin t → ZMod m) :
    lagrangeRecoverSecret hcop S (intCoalitionShares d a S) = d := by
  classical
  have hsum :
      (∑ j : S, (lagrangeInt n S j.val : ZMod m) *
        ((intCoalitionShares d a S j : ℤ) : ZMod m)) =
        (Nat.factorial n : ZMod m) * d := by
    dsimp only [intCoalitionShares]
    have hz := sum_lagrangeInt_mul_eval (n := n) (S := S)
      (f := thresholdPolyLift d a) (thresholdPolyLift_degree_lt htS d a)
    have hcast := congrArg (Int.cast (R := ZMod m)) hz
    simp only [Int.cast_sum, Int.cast_mul, thresholdPolyLift_eval_zero, Int.cast_natCast] at hcast
    rw [ZMod.natCast_zmod_val] at hcast
    rw [← hcast, Finset.sum_coe_sort S (fun i : Fin n =>
      (lagrangeInt n S i : ZMod m) *
        (((Polynomial.eval ((Fin.val i : ℤ) + 1) (thresholdPolyLift d a) : ℤ) : ZMod m)))]
  dsimp only [lagrangeRecoverSecret]
  rw [hsum]
  have hval : ((ZMod.unitOfCoprime (Nat.factorial n) hcop : (ZMod m)ˣ) : ZMod m) =
      (Nat.factorial n : ZMod m) := by
    simp [ZMod.coe_unitOfCoprime]
  rw [← hval, mul_comm _ d, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Explicit threshold-exceedance distinguisher over integer coalition shares (`t + 1` parties). -/
def lagrangeThresholdDistinguisher {m n : ℕ → ℕ}
    (hcop : ∀ k, Nat.Coprime (Nat.factorial (n k)) (m k))
    (S : ∀ k, Finset (Fin (n k))) (d₀ : ∀ k, ZMod (m k)) :
    ∀ k, ((j : S k) → ℤ) → ProbComp Bool :=
  fun k shares => pure (decide (lagrangeRecoverSecret (hcop k) (S k) shares = d₀ k))

/-- **Exact `= 1` threshold-exceedance share privacy break (`t + 1` corrupt parties)**: whenever
`t k < (S k).card`, `Nat.Coprime (n k)! (m k)`, and `d₀ k ≠ d₁ k`, `lagrangeThresholdDistinguisher`
achieves distinguishing advantage `= 1`, refuting `Game.IndistinguishableWithin` for any bound `< 1`
over arbitrary `Within` admitting it. -/
theorem not_intSharePrivacy_indistinguishableWithin_of_exceed
    {m n t : ℕ → ℕ} [∀ k, NeZero (m k)]
    (hcop : ∀ k, Nat.Coprime (Nat.factorial (n k)) (m k))
    (S : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k))
    {Resource : Type*}
    {Within : ℕ → Resource → (∀ k, ((j : S k) → ℤ) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ k r, t k < (S k).card ∧ d₀ k ≠ d₁ k ∧ ε k r < 1 ∧
      Within k r (lagrangeThresholdDistinguisher hcop S d₀)) :
    ¬ Game.IndistinguishableWithin
        (intSharePrivacyGame (t := t) S d₀) (intSharePrivacyGame (t := t) S d₁) Within ε := by
  intro hsec
  obtain ⟨k, r, htS, hne, hε, hw⟩ := hwitness
  have h0 : intSharePrivacyGame (t := t) S d₀
      (lagrangeThresholdDistinguisher hcop S d₀) k = PMF.pure true := by
    dsimp only [intSharePrivacyGame, lagrangeThresholdDistinguisher]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    simp [lagrangeRecoverSecret_eq (hcop k) htS (d₀ k) a]
  have h1 : intSharePrivacyGame (t := t) S d₁
      (lagrangeThresholdDistinguisher hcop S d₀) k = PMF.pure false := by
    dsimp only [intSharePrivacyGame, lagrangeThresholdDistinguisher]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    simp [lagrangeRecoverSecret_eq (hcop k) htS (d₁ k) a, hne.symm]
  have hadv := hsec k r (lagrangeThresholdDistinguisher hcop S d₀) hw
  rw [h0, h1, Game.advantage_pure_false] at hadv
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hadv
  exact (not_le_of_gt hε) hadv

/-- Threshold-exceedance root-forgery game giving `A` a challenge `x` and `t + 1` Shoup partial
signatures on `S` (`t < S.card`). -/
noncomputable def shoupExceedRootForgeGame {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (S : ∀ k, Finset (Fin (n k))) (dShare : ∀ k, ZMod (m k))
    (A : ∀ k, (ZMod (N k))ˣ → ((j : S k) → (ZMod (N k))ˣ) → ProbComp (ZMod (N k))ˣ) (k : ℕ) :
    Game :=
  (xGen k).bind fun x =>
    (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
      (ProbComp.eval (A k x (shoupCoalitionShares x (dShare k) a (S k)))).map fun y =>
        decide (y ^ e k = x)

/-- Threshold-exceedance root-forgery attacker combining `t + 1` Shoup partial signatures via
`combineShoup` and `extractSig`. -/
def shoupThresholdForger {N n e : ℕ → ℕ} (S : ∀ k, Finset (Fin (n k))) :
    ∀ k, (ZMod (N k))ˣ → ((j : S k) → (ZMod (N k))ˣ) → ProbComp (ZMod (N k))ˣ :=
  fun k x sigs =>
    let fullSigs : Fin (n k) → (ZMod (N k))ˣ := fun i =>
      if hi : i ∈ S k then sigs ⟨i, hi⟩ else 1
    let w := combineShoup (n k) (S k) fullSigs
    pure (extractSig (e k) (4 * (Nat.factorial (n k)) ^ 2) w x)

/-- **Exact `= 1` threshold-exceedance forgery against Shoup `2Δ` threshold RSA**: when
`t k < (S k).card`, combining the `t + 1` corrupt signers' Shoup shares forges a valid `e`-th root
with probability `1`, refuting `Game.SuccWithin _ Within ε` whenever `ε < 1`. -/
theorem not_shoupExceedRootForge_succWithin
    {N m t n e d : ℕ → ℕ} [∀ k, NeZero (m k)]
    {xGen : ∀ k, PMF (ZMod (N k))ˣ} {S : ∀ k, Finset (Fin (n k))} {dShare : ∀ k, ZMod (m k)}
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ k, (ZMod (N k))ˣ → ((j : S k) → (ZMod (N k))ˣ) → ProbComp (ZMod (N k))ˣ) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ k r, t k < (S k).card ∧ (N k).totient ∣ 4 * m k ∧
      e k * d k ≡ 1 [MOD m k] ∧ Nat.Coprime (e k) (4 * (Nat.factorial (n k)) ^ 2) ∧
      (dShare k).val ≡ d k [MOD m k] ∧ ε k r < 1 ∧
      Within k r (shoupThresholdForger (e := e) S)) :
    ¬ Game.SuccWithin (shoupExceedRootForgeGame (t := t) (e := e) xGen S dShare) Within ε := by
  intro hsec
  obtain ⟨k, r, htS, hm, hed, he, hsecD, hε, hw⟩ := hwitness
  have hgame : shoupExceedRootForgeGame (t := t) (e := e) xGen S dShare
      (shoupThresholdForger (e := e) S) k = PMF.pure true := by
    dsimp only [shoupExceedRootForgeGame, shoupThresholdForger]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    dsimp only [ProbComp.eval_pure, PMF.map, Function.comp_def]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (decide_eq_true_eq.mpr ?_)
    have hcomb :
        combineShoup (n k) (S k) (fun i =>
          if hi : i ∈ S k then shoupCoalitionShares x (dShare k) a (S k) ⟨i, hi⟩ else 1) =
        combineShoup (n k) (S k) (fun i =>
          partialSigShoup (n k) x ((thresholdPolyLift (dShare k) a).eval ((i.val : ℤ) + 1))) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [hi, shoupCoalitionShares]
    rw [hcomb]
    have hmod : (thresholdPolyLift (dShare k) a).eval 0 ≡ (d k : ℤ) [ZMOD m k] := by
      rw [thresholdPolyLift_eval_zero]
      exact Int.natCast_modEq_iff.mpr hsecD
    exact thresholdRSA_shoup_zmodUnits hm hed he x
      (thresholdPolyLift_degree_lt htS (dShare k) a) hmod
  have hprob := hsec k r (shoupThresholdForger (e := e) S) hw
  rw [hgame] at hprob
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hprob
  exact (not_le_of_gt hε) hprob

/-- Replace party `i₀`'s partial signature by `sigs i₀ * err`. -/
def corruptShareSigs {n : ℕ} {G : Type*} [CommGroup G]
    (sigs : Fin n → G) (i₀ : Fin n) (err : G) : Fin n → G :=
  fun i => if i = i₀ then sigs i * err else sigs i

/-- Multiplicative corruption of a single share `i₀ ∈ S` by `err` shifts
`(combineShoup n S sigs) ^ e` by `err ^ (2 * lagrangeInt n S i₀ * e)`. -/
theorem combineShoup_corruptShare_pow_e {n e : ℕ} {G : Type*} [CommGroup G]
    {S : Finset (Fin n)} (sigs : Fin n → G) {i₀ : Fin n} (hi₀ : i₀ ∈ S) (err : G) :
    (combineShoup n S (corruptShareSigs sigs i₀ err)) ^ e =
      (combineShoup n S sigs) ^ e * err ^ (2 * lagrangeInt n S i₀ * (e : ℤ)) := by
  classical
  have hcomb :
      combineShoup n S (corruptShareSigs sigs i₀ err) =
        combineShoup n S sigs * err ^ (2 * lagrangeInt n S i₀) := by
    simp only [combineShoup, corruptShareSigs]
    rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
    simp only [↓reduceIte, mul_zpow]
    have hrest :
        (∏ i ∈ S.erase i₀, (if i = i₀ then sigs i * err else sigs i) ^ (2 * lagrangeInt n S i)) =
          ∏ i ∈ S.erase i₀, sigs i ^ (2 * lagrangeInt n S i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]
    ac_rfl
  rw [hcomb, mul_pow, ← zpow_natCast (err ^ (2 * lagrangeInt n S i₀)), ← zpow_mul]

/-- Malicious share combiner returning `corruptShareSigs sigs i₀ err` so Shoup's verification check
`w ^ e = x ^ (4 * (n!)^2)` fails with probability `= 1`. -/
def corruptShareAttacker {n : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)]
    (i₀ : ∀ k, Fin (n k)) (err : ∀ k, G k) :
    ∀ k, G k → (Fin (n k) → G k) → ProbComp (Fin (n k) → G k) :=
  fun k _ sigs => pure (corruptShareSigs sigs (i₀ k) (err k))

/-- Invalid-share attack game: draws `x ← xGen k`, generates honest Shoup shares from `a`, passes
them to `A`, and succeeds iff `A`'s output fails Shoup's equation `w ^ e = x ^ (4 * (n!)^2)`. -/
noncomputable def shoupCorruptShareFailGame {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (S : ∀ k, Finset (Fin (n k))) (dShare : ∀ k, ZMod (m k))
    (A : ∀ k, (ZMod (N k))ˣ → (Fin (n k) → (ZMod (N k))ˣ) → ProbComp (Fin (n k) → (ZMod (N k))ˣ))
    (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
      let sigs := fun i : Fin (n k) =>
        partialSigShoup (n k) x ((thresholdPolyLift (dShare k) a).eval ((i.val : ℤ) + 1))
      (ProbComp.eval (A k x sigs)).map fun sigs' =>
        decide ((combineShoup (n k) (S k) sigs') ^ e k ≠ x ^ (4 * (Nat.factorial (n k)) ^ 2))

/-- **Exact `= 1` invalid-share verification failure**: corrupting a single share `i₀ ∈ S` by `err`
with `err ^ (2 * lagrangeInt n S i₀ * e) ≠ 1` breaks Shoup's `w ^ e = x ^ (4 * (n!)^2)` relation
with probability `1`, refuting `Game.SuccWithin _ Within ε` whenever `ε < 1`. -/
theorem not_shoupCorruptShareFail_succWithin
    {N m t n e d : ℕ → ℕ} [∀ k, NeZero (m k)]
    {xGen : ∀ k, PMF (ZMod (N k))ˣ} {S : ∀ k, Finset (Fin (n k))} {dShare : ∀ k, ZMod (m k)}
    (i₀ : ∀ k, Fin (n k)) (err : ∀ k, (ZMod (N k))ˣ)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (∀ k, (ZMod (N k))ˣ → (Fin (n k) → (ZMod (N k))ˣ) → ProbComp (Fin (n k) → (ZMod (N k))ˣ)) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hwitness : ∃ k r, t k < (S k).card ∧ (N k).totient ∣ 4 * m k ∧
      e k * d k ≡ 1 [MOD m k] ∧ (dShare k).val ≡ d k [MOD m k] ∧
      i₀ k ∈ S k ∧ (err k) ^ (2 * lagrangeInt (n k) (S k) (i₀ k) * (e k : ℤ)) ≠ 1 ∧
      ε k r < 1 ∧ Within k r (corruptShareAttacker i₀ err)) :
    ¬ Game.SuccWithin (shoupCorruptShareFailGame (t := t) (e := e) xGen S dShare) Within ε := by
  intro hsec
  obtain ⟨k, r, htS, hm, hed, hsecD, hi₀, herr, hε, hw⟩ := hwitness
  have hgame : shoupCorruptShareFailGame (t := t) (e := e) xGen S dShare
      (corruptShareAttacker i₀ err) k = PMF.pure true := by
    dsimp only [shoupCorruptShareFailGame, corruptShareAttacker]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ => ?_
    dsimp only [ProbComp.eval_pure, PMF.map, Function.comp_def]
    rw [PMF.pure_bind]
    refine congrArg PMF.pure (decide_eq_true_eq.mpr ?_)
    rcases hm with ⟨q, hq⟩
    have hN0 : N k ≠ 0 := fun h0 => by
      simp only [h0, Nat.totient_zero, zero_mul] at hq
      exact NeZero.ne (m k) (by omega)
    have : NeZero (N k) := ⟨hN0⟩
    have hx4m : x ^ (4 * m k) = 1 := by
      rw [hq, pow_mul, ← ZMod.card_units_eq_totient, pow_card_eq_one, one_pow]
    have hed4 : (x ^ 4) ^ (e k * d k) = x ^ 4 := by
      have hx4 : (x ^ 4) ^ m k = 1 := by rwa [← pow_mul]
      exact (pow_eq_pow_of_modEq hed hx4).trans (pow_one _)
    have hmod : (thresholdPolyLift (dShare k) a).eval 0 ≡ (d k : ℤ) [ZMOD m k] := by
      rw [thresholdPolyLift_eval_zero]
      exact Int.natCast_modEq_iff.mpr hsecD
    have hhonest := combineShoup_pow_e (G := (ZMod (N k))ˣ) hx4m hed4
      (thresholdPolyLift_degree_lt htS (dShare k) a) hmod
    rw [combineShoup_corruptShare_pow_e _ hi₀ (err k), hhonest]
    intro heq
    exact herr (mul_left_cancel (a := x ^ (4 * (Nat.factorial (n k)) ^ 2)) (by simpa using heq))
  have hprob := hsec k r (corruptShareAttacker i₀ err) hw
  rw [hgame] at hprob
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hprob
  exact (not_le_of_gt hε) hprob

end HonestExtractionAndThresholdExceedance

end Cslib.Crypto.Protocols.ThresholdRSA
