/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind

/-!
# Exact `0`-query bound and fixed-hash collision forgery witness for BLS signatures

Unconditional concrete `0`-query win probability and fixed-hash correctness / collision-forgery
witnesses for Boneh–Lynn–Shacham (BLS) signatures, building on `blsTypedROMScheme` in
`CslibFrontier/Crypto/Computational/Pairing/BLS.lean`. (See
`CslibFrontier/Crypto/Computational/WordAggregateSignature/BLS.lean` for naive BLS aggregate
signatures and the rogue-key attack.)

All bounds and attack witnesses in this module are original concrete witnesses (not registered
theorem endpoints of [BonehShoup2023]):

* `succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq` proves the exact `(2 * q - 1) / q ^ 2`
  win probability for the `0`-query dummy forger `blsZeroSigForger`.
* `blsFixedHashScheme_correct` and `succProbability_blsFixedHashScheme_collapsed_eq_one` establish
  honest correctness and a `1`-signing-query `= 1` forgery witness when the deterministic hash
  collapses two distinct messages.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.blsZeroSigForger`: `0`-query dummy forger outputting
  `(mStar, 0)`.
* `Cslib.Crypto.PairingGroupFamily.blsFixedHashScheme`: deterministic-hash BLS scheme using a
  fixed hash `H : List Bool → G₀`.
* `Cslib.Crypto.PairingGroupFamily.blsCollapsedHashForger`: `1`-signing-query forger exploiting a
  hash collision `H m₀ = H m₁`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.callBounded_blsZeroSigForger`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq`:
  exact `(2 * q - 1) / q ^ 2` win probability for the `0`-query zero-signature guesser.
* `Cslib.Crypto.PairingGroupFamily.blsFixedHashScheme_correct`,
  `Cslib.Crypto.PairingGroupFamily.callBounded_blsCollapsedHashForger`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_blsFixedHashScheme_collapsed_eq_one`:
  correctness of deterministic-hash BLS and `1`-signing-query `= 1` hash-collision forgery witness.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (pp. 627–629): background on BLS signatures
  (formalized in `BLS.lean` and `BLSSecurity.lean`).
-/

public section

namespace Cslib.Crypto

open Probability Protocols.ROMSignature
open scoped ENNReal NNReal

namespace PairingGroupFamily

/-! ### Exact `0`-query win probability and fixed-hash collision forgery witness -/

/-- The `0`-query dummy forger outputting `(mStar, 0)` on every public key. -/
@[expose] noncomputable def blsZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mStar : List Bool) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure (mStar, 0)

/-- `blsZeroSigForger` makes zero signing and zero random-oracle queries. -/
theorem callBounded_blsZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) (mStar : List Bool) :
    (P.blsZeroSigForger d mStar).CallBounded 0 0 := fun _ _ =>
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- Exact `0`-query win probability for `blsZeroSigForger` on `blsTypedROMScheme`: `(mStar, 0)`
verifies iff `α = 0 ∨ H(mStar) = 0`, which holds with exact probability `(2 * q - 1) / q ^ 2`
where `q = P.G₀.order d`. -/
theorem succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (mStar : List Bool) :
    Game.succProbability (eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar)) =
      ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q : ℕ := P.G₀.order d
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (P.G₀.prime_order d).ne_zero
  have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hq_ge : 1 ≤ q := (P.G₀.prime_order d).one_le
  let e₀ : ZMod q ≃ P.G₀.Carrier d := Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
  have hpair_iff (α γ : ZMod q) :
      P.pair d (e₀ γ) (α • P.G₁.generator d) = P.pair d 0 (P.G₁.generator d) ↔ α = 0 ∨ γ = 0 := by
    simp only [e₀, Equiv.ofBijective_apply, map_zero, LinearMap.zero_apply, map_smul,
      LinearMap.smul_apply, P.pair_generator, smul_smul]
    rw [← zero_smul (ZMod q) (P.GT.generator d),
      (P.GT.toFamily.smul_generator_injective d).eq_iff, mul_eq_zero]
  have heq : eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).map fun γ => decide (α = 0 ∨ γ = 0) := by
    simp only [eufCmaGame, blsTypedROMScheme, blsZeroSigForger, interp_norm, pmf_norm,
      run_oracle_of_lookup_eq_none List.lookup_nil, List.contains_nil, Bool.not_false,
      Bool.and_true]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    rw [← PMF.uniformOfFintype_map_equiv e₀]
    simp only [pmf_norm, hpair_iff]
    rfl
  have hinner (α : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).map fun γ => decide (α = 0 ∨ γ = 0)) true =
        if α = 0 then 1 else (q : ℝ≥0∞)⁻¹ := by
    split_ifs with hα
    · subst hα
      simp [ENNReal.mul_inv_cancel hq_ne hq_top]
    · rw [PMF.map_apply, tsum_eq_single (0 : ZMod q)]
      · simp [PMF.uniformOfFintype_apply, ZMod.card]
      · intro γ hγ; simp [hγ, hα]
  have hprob : eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar) true =
      ((2 * q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2 := by
    rw [heq, PMF.bind_apply, tsum_fintype]
    simp_rw [hinner, PMF.uniformOfFintype_apply, ZMod.card]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [↓reduceIte, mul_one]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod q),
        (q : ℝ≥0∞)⁻¹ * (if x = 0 then (1 : ℝ≥0∞) else (q : ℝ≥0∞)⁻¹) =
        ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
      rw [Finset.sum_congr rfl (g := fun _ => (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) fun x hx => by
          simp [(Finset.mem_erase.mp hx).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
    rw [hrest]
    nth_rw 1 [show (q : ℝ≥0∞)⁻¹ = (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hq_ne hq_top, one_mul]]
    rw [← add_mul, ← Nat.cast_add, show q + (q - 1) = 2 * q - 1 by omega,
      div_eq_mul_inv, sq, ENNReal.mul_inv (Or.inl hq_ne) (Or.inl hq_top)]
  apply ENNReal.coe_injective
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), hprob,
    ENNReal.coe_div (by exact_mod_cast pow_ne_zero 2 (P.G₀.prime_order d).ne_zero)]
  simp [q]

/-- Deterministic-hash BLS scheme using an arbitrary public hash `H : List Bool → G₀` in place of a
random oracle. -/
@[expose] noncomputable def blsFixedHashScheme (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H : List Bool → P.G₀.Carrier d) :
    Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  keyGen := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α)
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign α msg _ := pure (α • H msg)
  verify u msg σ := pure (decide (P.pair d (H msg) u = P.pair d σ (P.G₁.generator d)))

/-- **Correctness** of `blsFixedHashScheme`: every honest signature verifies for every hash `H`. -/
theorem blsFixedHashScheme_correct (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (H : List Bool → P.G₀.Carrier d) :
    (P.blsFixedHashScheme d H).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  simp only [blsFixedHashScheme, PMF.support_map, Set.mem_image] at hkeys
  obtain ⟨α, _, rfl⟩ := hkeys
  simp only [blsFixedHashScheme, interp_norm, pmf_norm, PMF.support_pure,
    Set.mem_singleton_iff] at hsigned hverified
  rw [hverified, hsigned]
  simp [map_smul, LinearMap.smul_apply]

/-- `1`-signing-query forger exploiting a hash collision `H m₀ = H m₁` (`m₀ ≠ m₁`). -/
@[expose] noncomputable def blsCollapsedHashForger (P : PairingGroupFamily) (d : P.G₀.Desc)
    (m₀ m₁ : List Bool) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let σ ← OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl m₀)
    return (m₁, σ)

/-- `blsCollapsedHashForger` makes at most `1` signing query and `0` random-oracle queries. -/
theorem callBounded_blsCollapsedHashForger (P : PairingGroupFamily) (d : P.G₀.Desc)
    (m₀ m₁ : List Bool) :
    (P.blsCollapsedHashForger d m₀ m₁).CallBounded 1 0 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · change OracleComp.IsCostBounded signingCost
      (PFunctor.FreeM.liftBind (Sum.inl m₀) fun σ => pure (m₁, σ)) 1
    exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [signingCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  · change OracleComp.IsCostBounded hashCost
      (PFunctor.FreeM.liftBind (Sum.inl m₀) fun σ => pure (m₁, σ)) 0
    exact OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [hashCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Internal attack witness when the hash collapses two distinct messages (`H m₀ = H m₁`): a
`1`-signing-query forger wins EUF-CMA against `blsFixedHashScheme P d H` with exact probability
`1`. -/
theorem succProbability_blsFixedHashScheme_collapsed_eq_one (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (H : List Bool → P.G₀.Carrier d)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (hcoll : H m₀ = H m₁) :
    Game.succProbability (eufCmaGame (P.blsFixedHashScheme d H)
      (P.blsCollapsedHashForger d m₀ m₁)) = 1 := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hgame : eufCmaGame (P.blsFixedHashScheme d H)
      (P.blsCollapsedHashForger d m₀ m₁) = PMF.pure true := by
    simp only [eufCmaGame, blsFixedHashScheme, blsCollapsedHashForger, handler,
      interp_norm, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    simp [StateT.run, pmf_norm, hcoll, map_smul, hne.symm]
  rw [hgame]
  simp [Game.succProbability]

end PairingGroupFamily

end Cslib.Crypto
