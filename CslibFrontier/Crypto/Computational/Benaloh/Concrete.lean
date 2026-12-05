/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Benaloh
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.Uniform

/-!
# Concrete Privacy and `r`-th Residuosity Transfer for Benaloh Encryption

This module lifts the exact `PMF` coset-uniformity, re-randomization, and fixed-modulus `r`-th
residuosity bridge of `CslibFrontier/Crypto/Computational/Benaloh.lean` to resource-indexed concrete
games (`Game.IndistinguishableWithin`) and decryption-distinguisher non-vacuity refutations.

## Model and scope

* `benalohEncryptMod_indistinguishableWithin`, `benalohRerandomize_indistinguishableWithin`, and
  `benalohMul_indistinguishableWithin` are **unconditional information-theoretic** identities
  (`ε = 0` for arbitrary `Within`, even time-unbounded distinguishers).
* `benalohEnc_indistinguishableWithin_of_reduction_le` is a conditional algebraic step helper: it
  makes no PPT / resource-preservation claim on `benalohShiftDistinguisher`, and per `#11120` /
  `#5285` transition-only `Within` predicates cannot satisfy non-trivial computational `r`-th
  residuosity premises until shared description-size budgets exist (`#5285`).

## Main definitions

* `Cslib.Crypto.Benaloh.benalohEncGame`: Benaloh encryption experiment sampling uniform unit `u`.
* `Cslib.Crypto.Benaloh.benalohRthResGame`, `Cslib.Crypto.Benaloh.benalohUniformUnitGame`,
  `Cslib.Crypto.Benaloh.benalohShiftDistinguisher`: fixed-modulus `r`-th residue vs. uniform unit
  games and explicit message-shift distinguisher.

## Main results

* `Cslib.Crypto.Benaloh.benalohEncryptMod_indistinguishableWithin`,
  `Cslib.Crypto.Benaloh.benalohRerandomize_indistinguishableWithin`,
  `Cslib.Crypto.Benaloh.benalohMul_indistinguishableWithin`: game-level exact `0`-error packagings
  of `encryptDist_mod`, `rerandomize_eq_encryptDist`, and `encryptDist_mul_encryptDist`.
* `Cslib.Crypto.Benaloh.benalohEnc_indistinguishableWithin_of_reduction_le`: conditional `2`-hop
  `r`-th residuosity transfer helper (`abs_encryptDist_sub_le_rthResiduosity`). Makes no PPT
  claim on `benalohShiftDistinguisher`.
* `Cslib.Crypto.Benaloh.not_benalohEnc_indistinguishableWithin_ne_mod`,
  `Cslib.Crypto.Benaloh.not_benalohRerandomize_indistinguishableWithin_ne_dec`: non-vacuity
  refutations via `P.decrypt` when `m₀ % r ≠ m₁ % r` or `P.decrypt c ≠ some m`.
-/

public section

namespace Cslib.Crypto.Benaloh

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Exact `0`-advantage modular and re-randomization privacy -/

section ExactPrivacy

/-- Benaloh encryption experiment sampling a uniform blinding unit in `(ZMod (P n).modulus)ˣ`. -/
@[expose] noncomputable def benalohEncGame (P : ℕ → BenalohParams) (m : ℕ → ℕ)
    {Adversary : Type*} (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game)
    (A : Adversary) (n : ℕ) : Game :=
  ((P n).encryptDist (m n)).bind (D A n)

/-- **Exact `0`-advantage congruence privacy:** plaintexts congruent modulo `(P n).r` induce the
exact same ciphertext distribution (`advantage = 0`), even against unbounded distinguishers. -/
theorem benalohEncryptMod_indistinguishableWithin (P : ℕ → BenalohParams) (m₀ m₁ : ℕ → ℕ)
    (hmod : ∀ n, m₀ n ≡ m₁ n [MOD (P n).r])
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (benalohEncGame P m₀ D) (benalohEncGame P m₁ D) Within (fun _ _ => 0) := by
  intro n _ A _
  rw [benalohEncGame, benalohEncGame, (P n).encryptDist_mod (m₀ n),
    (P n).encryptDist_mod (m₁ n), hmod n, Game.advantage_self]

/-- **Exact `0`-advantage ciphertext re-randomization privacy:** multiplying any valid ciphertext
`c n` (`(P n).decrypt (c n) = some (m n)`) by `v ^ (P n).r` yields the fresh distribution
`(P n).encryptDist (m n)`. -/
theorem benalohRerandomize_indistinguishableWithin (P : ℕ → BenalohParams)
    (c : ∀ n, (ZMod (P n).modulus)ˣ) (m : ℕ → ℕ)
    (hc : ∀ n, (P n).decrypt (c n) = some (m n))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((PMF.uniformOfFintype (ZMod (P n).modulus)ˣ).map
        fun v => c n * v ^ (P n).r).bind (D A n))
      (benalohEncGame P m D) Within (fun _ _ => 0) := by
  intro n _ A _
  dsimp only
  rw [benalohEncGame, (P n).rerandomize_eq_encryptDist (hc n), Game.advantage_self]

/-- **Exact `0`-advantage homomorphic product privacy:** multiplying fresh encryptions of `m₁ n`
and `m₂ n` is identically distributed to a fresh encryption of `(m₁ n + m₂ n) % (P n).r`. -/
theorem benalohMul_indistinguishableWithin (P : ℕ → BenalohParams) (m₁ m₂ : ℕ → ℕ)
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) :
    Game.IndistinguishableWithin
      (fun A n => ((P n).encryptDist (m₁ n) |>.bind fun c₁ =>
        ((P n).encryptDist (m₂ n)).map fun c₂ => c₁ * c₂).bind (D A n))
      (benalohEncGame P (fun n => (m₁ n + m₂ n) % (P n).r) D) Within (fun _ _ => 0) := by
  intro n _ A _
  dsimp only
  rw [benalohEncGame, (P n).encryptDist_mul_encryptDist, Game.advantage_self]

end ExactPrivacy

/-! ### Conditional `r`-th residuosity transfer helper -/

section ResiduosityTransfer

/-- Real `r`-th residuosity experiment sampling from `rthResidueDist (P n).modulus (P n).r`. -/
@[expose] noncomputable def benalohRthResGame (P : ℕ → BenalohParams) {Adversary : Type*}
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) (A : Adversary) (n : ℕ) : Game :=
  (rthResidueDist (P n).modulus (P n).r).bind (D A n)

/-- Ideal uniform-unit experiment sampling from `PMF.uniformOfFintype (ZMod (P n).modulus)ˣ`. -/
@[expose] noncomputable def benalohUniformUnitGame (P : ℕ → BenalohParams) {Adversary : Type*}
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) (A : Adversary) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (P n).modulus)ˣ).bind (D A n)

/-- Explicit message-shift distinguisher `z ↦ D A n ((P n).y ^ (m n) * z)`. -/
@[expose] def benalohShiftDistinguisher (P : ℕ → BenalohParams) (m : ℕ → ℕ)
    {Adversary : Type*} (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game)
    (A : Adversary) (n : ℕ) (z : (ZMod (P n).modulus)ˣ) : Game :=
  D A n ((P n).y ^ m n * z)

/-- **Conditional Benaloh `r`-th residuosity transfer helper (`…_of_reduction_le`):** bounds
`benalohEncGame P m₀` vs. `benalohEncGame P m₁` under `Within` by the sum of the two
`r`-th residue vs. uniform-unit distinguishing advantages of `benalohShiftDistinguisher P m₀ D`
and `benalohShiftDistinguisher P m₁ D`. Makes no PPT claim. -/
theorem benalohEnc_indistinguishableWithin_of_reduction_le (P : ℕ → BenalohParams)
    (m₀ m₁ : ℕ → ℕ) {Adversary Resource : Type*}
    (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, (ZMod (P n).modulus)ˣ → Game) {ε₀ ε₁ : ℕ → Resource → ℝ≥0}
    (h₀ : Game.IndistinguishableWithin
      (benalohRthResGame P (benalohShiftDistinguisher P m₀ D))
      (benalohUniformUnitGame P (benalohShiftDistinguisher P m₀ D)) Within ε₀)
    (h₁ : Game.IndistinguishableWithin
      (benalohRthResGame P (benalohShiftDistinguisher P m₁ D))
      (benalohUniformUnitGame P (benalohShiftDistinguisher P m₁ D)) Within ε₁) :
    Game.IndistinguishableWithin
      (benalohEncGame P m₀ D) (benalohEncGame P m₁ D) Within (fun n r => ε₀ n r + ε₁ n r) := by
  intro n r A hw
  have hreal := (P n).abs_encryptDist_sub_le_rthResiduosity (m₀ n) (m₁ n) (D A n)
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    NNReal.coe_add]
  have hw₀ : (Game.advantage
      (benalohRthResGame P (benalohShiftDistinguisher P m₀ D) A n)
      (benalohUniformUnitGame P (benalohShiftDistinguisher P m₀ D) A n) : ℝ) ≤ ε₀ n r :=
    NNReal.coe_le_coe.mpr (h₀ n r A hw)
  have hw₁ : (Game.advantage
      (benalohRthResGame P (benalohShiftDistinguisher P m₁ D) A n)
      (benalohUniformUnitGame P (benalohShiftDistinguisher P m₁ D) A n) : ℝ) ≤ ε₁ n r :=
    NNReal.coe_le_coe.mpr (h₁ n r A hw)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hw₀ hw₁
  change |((benalohEncGame P m₀ D A n) true).toReal -
      ((benalohEncGame P m₁ D A n) true).toReal| ≤ (ε₀ n r : ℝ) + ε₁ n r
  exact hreal.trans (add_le_add hw₀ hw₁)

end ResiduosityTransfer

/-! ### Non-vacuity boundary refutations -/

section NonVacuity

/-- **Distinct modular-class refutation (`m₀ % r ≠ m₁ % r`):** `P.decrypt` distinguishes
`benalohEncGame P m₀` from `benalohEncGame P m₁` with advantage `1 > 2⁻¹`. -/
theorem not_benalohEnc_indistinguishableWithin_ne_mod (P : ℕ → BenalohParams) (m₀ m₁ : ℕ → ℕ)
    (hne : m₀ 0 % (P 0).r ≠ m₁ 0 % (P 0).r) :
    ¬ Game.IndistinguishableWithin
        (benalohEncGame P m₀
          (fun (_ : Unit) n c => PMF.pure (decide ((P n).decrypt c = some (m₀ n % (P n).r)))))
        (benalohEncGame P m₁
          (fun (_ : Unit) n c => PMF.pure (decide ((P n).decrypt c = some (m₀ n % (P n).r)))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro h
  have hw := h 0 () () trivial
  have hL : benalohEncGame P m₀
      (fun _ n c => PMF.pure (decide ((P n).decrypt c = some (m₀ n % (P n).r)))) () 0 =
      PMF.pure true := by
    rw [benalohEncGame, BenalohParams.encryptDist, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun u : (ZMod (P 0).modulus)ˣ =>
        PMF.pure (decide ((P 0).decrypt (encrypt (P 0).y (P 0).r (m₀ 0) u) =
          some (m₀ 0 % (P 0).r)))) = fun _ => PMF.pure true := by
      funext u
      simp [(P 0).decrypt_encrypt_mod]
    rw [hfun, PMF.bind_const]
  have hR : benalohEncGame P m₁
      (fun _ n c => PMF.pure (decide ((P n).decrypt c = some (m₀ n % (P n).r)))) () 0 =
      PMF.pure false := by
    rw [benalohEncGame, BenalohParams.encryptDist, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun u : (ZMod (P 0).modulus)ˣ =>
        PMF.pure (decide ((P 0).decrypt (encrypt (P 0).y (P 0).r (m₁ 0) u) =
          some (m₀ 0 % (P 0).r)))) = fun _ => PMF.pure false := by
      funext u
      simp [(P 0).decrypt_encrypt_mod, hne.symm]
    rw [hfun, PMF.bind_const]
  rw [hL, hR, Game.advantage_pure_false, Game.succProbability] at hw
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hw
  rw [← NNReal.coe_le_coe] at hw
  norm_num at hw

/-- **Ciphertext-decryption consistency refutation (`decrypt c ≠ some m`):** if `(P 0).decrypt
(c 0) ≠ some (m 0)`, re-randomizing `c 0` preserves its own decryption class and is distinguished
from `(P 0).encryptDist (m 0)` with advantage `1 > 2⁻¹` when `m 0 < (P 0).r`. -/
theorem not_benalohRerandomize_indistinguishableWithin_ne_dec (P : ℕ → BenalohParams)
    (c : ∀ n, (ZMod (P n).modulus)ˣ) (m : ℕ → ℕ)
    (hm : m 0 < (P 0).r) (hne : (P 0).decrypt (c 0) ≠ some (m 0)) :
    ¬ Game.IndistinguishableWithin
        (fun (_ : Unit) n => ((PMF.uniformOfFintype (ZMod (P n).modulus)ˣ).map
          fun v => c n * v ^ (P n).r).bind fun z =>
            PMF.pure (decide ((P n).decrypt z = some (m n))))
        (benalohEncGame P m
          (fun (_ : Unit) n z => PMF.pure (decide ((P n).decrypt z = some (m n)))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  intro h
  have hw := h 0 () () trivial
  have hL : ((PMF.uniformOfFintype (ZMod (P 0).modulus)ˣ).map
        fun v => c 0 * v ^ (P 0).r).bind
      (fun z => PMF.pure (decide ((P 0).decrypt z = some (m 0)))) = PMF.pure false := by
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun v : (ZMod (P 0).modulus)ˣ =>
        PMF.pure (decide ((P 0).decrypt (c 0 * v ^ (P 0).r) = some (m 0)))) =
        fun _ => PMF.pure false := by
      funext v
      simp [(P 0).decrypt_rerandomize, hne]
    rw [hfun, PMF.bind_const]
  have hR : benalohEncGame P m
      (fun _ n z => PMF.pure (decide ((P n).decrypt z = some (m n)))) () 0 =
      PMF.pure true := by
    rw [benalohEncGame, BenalohParams.encryptDist, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hfun : (fun u : (ZMod (P 0).modulus)ˣ =>
        PMF.pure (decide ((P 0).decrypt (encrypt (P 0).y (P 0).r (m 0) u) = some (m 0)))) =
        fun _ => PMF.pure true := by
      funext u
      simp [(P 0).decrypt_encrypt hm]
    rw [hfun, PMF.bind_const]
  dsimp only at hw
  rw [hL, hR, Game.advantage_comm, Game.advantage_pure_false, Game.succProbability] at hw
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hw
  rw [← NNReal.coe_le_coe] at hw
  norm_num at hw

end NonVacuity

end Cslib.Crypto.Benaloh
