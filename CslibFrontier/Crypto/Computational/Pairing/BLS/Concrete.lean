/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete SUF/EUF equivalences, exact `0`-query bound, and forgery witnesses for BLS signatures

Setup-lifted concrete SUF-CMA / EUF-CMA game equivalences (`Game.SuccWithin`), exact `0`-query win
probability, honest same-message aggregate verification, fixed-hash correctness, and explicit `= 1`
forgery witnesses for Boneh–Lynn–Shacham (BLS) signatures, building on
`CslibFrontier/Crypto/Computational/Pairing/BLS.lean`.

All concrete `Game.SuccWithin` equivalences, exact bounds, and attack witnesses in this module are
original library packagings/witnesses (not registered theorem endpoints of [BonehShoup2023]):

* `blsTyped_sufCma_succWithin_iff_eufCma_succWithin`,
  `blsNative_sufCma_succWithin_iff_eufCma_succWithin`, and
  `blsNativeGame_sufCma_succWithin_iff_eufCma` lift unique-signature SUF-CMA / EUF-CMA game
  identities to `Game.SuccWithin` over arbitrary `{Within}` resource classes.
* `succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq` proves the exact `(2 * q - 1) / q ^ 2`
  win probability for the `0`-query dummy forger `blsZeroSigForger`.
* `blsNaiveAggregateVerify_honest_eq_true`, `blsFixedHashScheme_correct`, and the `= 1`
  witnesses (`succProbability_blsZeroKeyEufCmaGame_eq_one`,
  `succProbability_blsRogueKeyGame_eq_one`, `succProbability_blsFixedHashScheme_collapsed_eq_one`)
  are unconditional game-level identities.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.blsTypedEufCmaGame`,
  `Cslib.Crypto.PairingGroupFamily.blsTypedSufCmaGame`: setup-lifted typed BLS games.
* `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeEufCmaGame`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeSufCmaGame`: setup-lifted native word-level
  BLS `Forger` games.
* `Cslib.Crypto.PairingGroupFamily.blsZeroSigForger`,
  `Cslib.Crypto.PairingGroupFamily.blsZeroKeyEufCmaGame`,
  `Cslib.Crypto.PairingGroupFamily.blsNaiveAggregateVerify`,
  `Cslib.Crypto.PairingGroupFamily.BLSRogueKeyAdversary`,
  `Cslib.Crypto.PairingGroupFamily.blsRogueKeyGame`,
  `Cslib.Crypto.PairingGroupFamily.blsRogueKeyAttack`,
  `Cslib.Crypto.PairingGroupFamily.blsFixedHashScheme`,
  `Cslib.Crypto.PairingGroupFamily.blsCollapsedHashForger`: concrete lower-bound, fixed-hash, and
  `= 1` forgery witnesses (including naive same-message aggregate verification without proofs of
  possession).

## Main results

* `Cslib.Crypto.PairingGroupFamily.blsTypedSufCmaGame_eq_eufCmaGame`,
  `Cslib.Crypto.PairingGroupFamily.blsTyped_sufCma_succWithin_iff_eufCma_succWithin`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNative_sufCma_succWithin_iff_eufCma_succWithin`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeSufCmaGame_eq_eufCmaGame`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeGame_sufCma_succWithin_iff_eufCma`:
  concrete SUF-CMA / EUF-CMA game equalities and `Game.SuccWithin` equivalences over arbitrary
  `{Within}`.
* `Cslib.Crypto.PairingGroupFamily.callBounded_blsZeroSigForger`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_eq`:
  exact `(2 * q - 1) / q ^ 2` win probability for the `0`-query zero-signature guesser.
* `Cslib.Crypto.PairingGroupFamily.succProbability_blsZeroKeyEufCmaGame_eq_one`: exact `= 1`
  forgery witness for zero secret keys.
* `Cslib.Crypto.PairingGroupFamily.blsNaiveAggregateVerify_honest_eq_true`,
  `Cslib.Crypto.PairingGroupFamily.isQueryBounded_blsRogueKeyAttack`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_blsRogueKeyGame_eq_one`: honest same-message
  aggregate verification and `1`-query `= 1` rogue-key attack without proofs of possession.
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

/-! ### Setup-lifted typed games and SUF-CMA / EUF-CMA equivalences -/

/-- Setup-lifted EUF-CMA game for the typed BLS scheme `P.blsTypedROMScheme`. -/
@[expose] noncomputable def blsTypedEufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => eufCmaGame (P.blsTypedROMScheme d) (A n d)

/-- Setup-lifted SUF-CMA game for the typed BLS scheme `P.blsTypedROMScheme`. -/
@[expose] noncomputable def blsTypedSufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => sufCmaGame (P.blsTypedROMScheme d) (A n d)

/-- Typed BLS SUF-CMA and EUF-CMA define identical games after setup. -/
theorem blsTypedSufCmaGame_eq_eufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) :
    P.blsTypedSufCmaGame setup A n = P.blsTypedEufCmaGame setup A n := by
  simp only [blsTypedSufCmaGame, blsTypedEufCmaGame,
    P.sufCmaGame_blsTypedROMScheme_eq_eufCmaGame]

/-- Concrete equivalence between typed BLS SUF-CMA and EUF-CMA over arbitrary `{Within}`. -/
theorem blsTyped_sufCma_succWithin_iff_eufCma_succWithin (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (P.blsTypedSufCmaGame setup) Within ε ↔
      Game.SuccWithin (P.blsTypedEufCmaGame setup) Within ε := by
  simp only [Game.SuccWithin, P.blsTypedSufCmaGame_eq_eufCmaGame]

end PairingGroupFamily

namespace DecodablePairingGroupFamily

/-! ### Setup-lifted native games and SUF-CMA / EUF-CMA equivalences -/

/-- Concrete equivalence between SUF-CMA and EUF-CMA for `blsNativeROMScheme` word forgers over
arbitrary resource predicates `{Within}`. -/
theorem blsNative_sufCma_succWithin_iff_eufCma_succWithin (P : DecodablePairingGroupFamily)
    (desc : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (desc n))]
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (fun A n => wordSufCmaGame
        ⟨P.G₀.encode (desc n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (desc n)) (A n))
      Within ε ↔
    Game.SuccWithin (fun A n => wordEufCmaGame
        ⟨P.G₀.encode (desc n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (desc n)) (A n))
      Within ε := by
  simp only [Game.SuccWithin, P.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame]

/-- Setup-lifted EUF-CMA game for the native word-level BLS scheme `P.blsNativeROMScheme`. -/
@[expose] noncomputable def blsNativeEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => eufCmaGame (P.blsNativeROMScheme n d) (A n d)

/-- Setup-lifted SUF-CMA game for the native word-level BLS scheme `P.blsNativeROMScheme`. -/
@[expose] noncomputable def blsNativeSufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => sufCmaGame (P.blsNativeROMScheme n d) (A n d)

/-- Native BLS SUF-CMA and EUF-CMA `Forger` games define identical games after setup. -/
theorem blsNativeSufCmaGame_eq_eufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) :
    P.blsNativeSufCmaGame setup A n = P.blsNativeEufCmaGame setup A n := by
  simp only [blsNativeSufCmaGame, blsNativeEufCmaGame,
    P.sufCmaGame_blsNativeROMScheme_eq_eufCmaGame]

/-- Concrete equivalence between native BLS SUF-CMA and EUF-CMA `Forger` games over arbitrary
`{Within}`. -/
theorem blsNativeGame_sufCma_succWithin_iff_eufCma (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (P.blsNativeSufCmaGame setup) Within ε ↔
      Game.SuccWithin (P.blsNativeEufCmaGame setup) Within ε := by
  simp only [Game.SuccWithin, P.blsNativeSufCmaGame_eq_eufCmaGame]

end DecodablePairingGroupFamily

namespace PairingGroupFamily

/-! ### Exact `0`-query win probability and internal `= 1` forgery witnesses -/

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
    simp only [eufCmaGame, blsTypedROMScheme, blsZeroSigForger, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, PMF.pure_bind,
      OracleComp.interpret_pure, StateT.run_pure, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, run_oracle_of_lookup_eq_none List.lookup_nil,
      List.contains_nil, Bool.not_false, Bool.and_true]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    rw [← PMF.uniformOfFintype_map_equiv e₀]
    dsimp only [Functor.map, StateT.run]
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

/-- Known/zero secret-key BLS EUF-CMA game (`sk = 0`, `pk = 0`). -/
@[expose] noncomputable def blsZeroKeyEufCmaGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)]
    (A : Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) :
    Game :=
  let zeroScheme : Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) :=
    { (P.blsTypedROMScheme d) with keyGen := PMF.pure (0, 0) }
  eufCmaGame zeroScheme A

/-- With `sk = 0`, `blsZeroSigForger` forges on `mStar` with exact probability `1`. -/
theorem succProbability_blsZeroKeyEufCmaGame_eq_one (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mStar : List Bool) :
    Game.succProbability (P.blsZeroKeyEufCmaGame d (P.blsZeroSigForger d mStar)) = 1 := by
  have hgame : P.blsZeroKeyEufCmaGame d (P.blsZeroSigForger d mStar) = PMF.pure true := by
    simp only [blsZeroKeyEufCmaGame, eufCmaGame, blsTypedROMScheme, blsZeroSigForger,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.pure_bind,
      OracleComp.interpret_pure, StateT.run_pure, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, run_oracle_of_lookup_eq_none List.lookup_nil,
      List.contains_nil, Bool.not_false, Bool.and_true, map_zero, LinearMap.zero_apply, decide_true]
    dsimp only [Functor.map, StateT.run]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hgame]
  simp [Game.succProbability]

/-- Naive **same-message** multi-signer BLS aggregate verification without proofs of possession:
checks `e(h, ∑ pks) = e(σ, g₁)` for a single shared message digest `h`. -/
@[expose] def blsNaiveAggregateVerify (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pks : List (P.G₁.Carrier d)) (h σ : P.G₀.Carrier d) : Bool :=
  decide (P.pair d h pks.sum = P.pair d σ (P.G₁.generator d))

/-- Honest same-message aggregate signatures verify under `blsNaiveAggregateVerify`: for any list
of secret keys `sks`, summing individual signatures `α • h` verifies against `α • g₁`. -/
theorem blsNaiveAggregateVerify_honest_eq_true (P : PairingGroupFamily) (d : P.G₀.Desc)
    (sks : List (ZMod (P.G₀.order d))) (h : P.G₀.Carrier d) :
    P.blsNaiveAggregateVerify d (sks.map (· • P.G₁.generator d)) h
      (sks.map (· • h)).sum = true := by
  simp only [blsNaiveAggregateVerify, decide_eq_true_eq]
  induction sks with
  | nil => simp
  | cons α tl ih => simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ih]

/-- Adversary interface against naive same-message aggregate BLS (`blsNaiveAggregateVerify`). -/
structure BLSRogueKeyAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Chooses rogue key and queries the hash oracle to produce `(pk₁, m, σ)`. -/
  attack : P.G₁.Carrier d →
    OracleComp (fun _ : List Bool => P.G₀.Carrier d)
      (P.G₁.Carrier d × List Bool × P.G₀.Carrier d)

/-- Internal rogue-key game for naive same-message aggregate BLS: honest signer `0` uses
`blsTypedROMScheme.keyGen`; the adversary gets `pk₀`, queries the shared random oracle `H`, outputs
`(pk₁, m, σ)`, and wins iff `blsNaiveAggregateVerify P d [pk₀, pk₁] H(m) σ = true`. -/
@[expose] noncomputable def blsRogueKeyGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (A : BLSRogueKeyAdversary P d) : Game := do
  let (pk₀, _) ← (P.blsTypedROMScheme d).keyGen
  let ((pk₁, m, σ), cache) ← (OracleComp.interpret (oracle (P.G₀.Carrier d)) (A.attack pk₀)).run []
  let (h, _) ← (oracle (P.G₀.Carrier d) m).run cache
  return P.blsNaiveAggregateVerify d [pk₀, pk₁] h σ

/-- Concrete rogue-key adversary parameterized by `(mStar, β)`: registers `pk₁ = β • g₁ - pk₀` and
outputs the forged aggregate signature `β • H(mStar)`. -/
@[expose] def blsRogueKeyAttack (P : PairingGroupFamily) (d : P.G₀.Desc) (mStar : List Bool)
    (β : ZMod (P.G₀.order d)) : BLSRogueKeyAdversary P d where
  attack pk₀ := do
    let h ← OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) mStar
    return (β • P.G₁.generator d - pk₀, mStar, β • h)

/-- `blsRogueKeyAttack` makes at most `1` hash-oracle query. -/
theorem isQueryBounded_blsRogueKeyAttack (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mStar : List Bool) (β : ZMod (P.G₀.order d)) (pk₀ : P.G₁.Carrier d) :
    ((P.blsRogueKeyAttack d mStar β).attack pk₀).IsQueryBounded 1 := by
  change OracleComp.IsQueryBounded
    (PFunctor.FreeM.liftBind mStar fun h => pure (β • P.G₁.generator d - pk₀, mStar, β • h)) 1
  exact OracleComp.IsCostBounded.liftBind_iff.mpr
    ⟨le_rfl, fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Internal attack witness against naive same-message aggregate verification without proofs of
possession: `blsRogueKeyAttack P d mStar β` wins `blsRogueKeyGame` with exact probability `1` for
every `(mStar, β)` and every pairing group `P`. -/
theorem succProbability_blsRogueKeyGame_eq_one (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mStar : List Bool) (β : ZMod (P.G₀.order d)) :
    Game.succProbability (P.blsRogueKeyGame d (P.blsRogueKeyAttack d mStar β)) = 1 := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hinner : ∀ (α : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d),
      ((oracle (P.G₀.Carrier d) mStar).run [(mStar, h)]).bind (fun h' =>
        PMF.pure (P.blsNaiveAggregateVerify d
          [α • P.G₁.generator d, β • P.G₁.generator d - α • P.G₁.generator d]
          h'.fst (β • h))) = PMF.pure true := fun α h => by
    rw [run_oracle_of_lookup_eq_some (c := h) (by simp), PMF.pure_bind]
    simp [blsNaiveAggregateVerify, map_smul, LinearMap.smul_apply]
  have hgame : P.blsRogueKeyGame d (P.blsRogueKeyAttack d mStar β) = PMF.pure true := by
    simp only [blsRogueKeyGame, blsTypedROMScheme, blsRogueKeyAttack,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, run_oracle_of_lookup_eq_none List.lookup_nil]
    rw [PMF.bind_map]
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun h _ => ?_).trans
      (PMF.bind_const _ _)
    exact hinner α h
  rw [hgame]
  simp [Game.succProbability]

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
  simp only [blsFixedHashScheme, Probability.PMF.monad_pure_eq_pure,
    OracleComp.interpret_pure, StateT.run_pure, PMF.support_pure,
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
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.bind_map,
      Function.comp_def, PMF.pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [StateT.run]
    simp [PMF.pure_bind, hcoll, map_smul, hne.symm]
  rw [hgame]
  simp [Game.succProbability]

end PairingGroupFamily

end Cslib.Crypto
