/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig
public import CslibFrontier.Crypto.Game.Concrete
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card

/-!
# Concrete rerandomization-hiding, key-guessing, and BLS-reduction bounds for BGLS VES

Builds resource-indexed `Game.IndistinguishableWithin` and `Game.SuccWithin` concrete bounds over
`Cslib.Crypto.VerifiablyEncryptedSig`:

1. **Exact (`ε = 0`) rerandomization hiding (`vesReRand_indistinguishableWithin_of_eq_smul`,
   `vesReRand_indistinguishableWithin`):**
   Every valid `VES` ciphertext generated with `μ ∈ ⟨g₁⟩` and `adjudicate skA ves = skS • h` (and
   every valid `VES` in a prime-order cyclic `LeftNondegenerate` group `G₁`) has exact zero
   distinguishing advantage between `reRandDist` and `createVESDist` against any resource class.
2. **Non-subgroup hiding refutation (`advantage_vesReRand_subgroup_eq_one`,
   `not_vesReRand_indistinguishableWithin_of_not_smul`):**
   Explicit subgroup-membership distinguisher `vesSubgroupDistinguisher` achieves exact advantage
   `1` whenever `ves.mu ∉ ⟨g₁⟩`, proving the `μ ∈ ⟨g₁⟩` / prime-order cyclicity condition is
   necessary for `< 1` hiding.
3. **Unconditional key-guessing bound and tightness witness (`succWithin_vesKeyGuessGame`,
   `succProbability_vesKeyGuessGame_zero_eq`):**
   Over uniform `skS : ZMod (q n)` (`[Fact (q n).Prime]`), any keyless `VES` adversary succeeds
   against `verifyVES` with probability at most `(q n)⁻¹` whenever `pair h g₂ ≠ 0`, and the zero
   ciphertext `(0, 0)` achieves exact success probability `(q n)⁻¹`.
4. **Conditional VES -> BLS unforgeability reduction step helper (`#5285`, `#11120`):**
   `vesUnforge_succWithin_of_reduction_le` lifts any `(BLSWithin, ε)` BLS-unforgeability bound on
   `blsForgeGame` through `vesAdjudicateAdversary` to a `(Within, ε)` bound on `vesUnforgeGame`.

## Scope

Fixed-group-family concrete games; polynomial-time Turing encodings (`IsPPT`) and full
multi-query chosen-message / co-CDH signing oracles are out of scope (`#5285`, `#11120`).

## Main definitions

* `Cslib.Crypto.VerifiablyEncryptedSig.vesReRandGame`, `vesCreateVESGame`,
  `vesSubgroupDistinguisher`: concrete rerandomization-hiding games and subgroup test.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesKeyGuessGame`, `vesZeroAdversary`: uniform signer-key
  guessing game and matching tightness witness.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesUnforgeGame`, `blsForgeGame`,
  `vesAdjudicateAdversary`: VES/BLS unforgeability games and adjudication reduction map.

## Main results

* `Cslib.Crypto.VerifiablyEncryptedSig.vesReRand_indistinguishableWithin_of_eq_smul`,
  `Cslib.Crypto.VerifiablyEncryptedSig.vesReRand_indistinguishableWithin`: exact `0`-advantage
  rerandomization hiding.
* `Cslib.Crypto.VerifiablyEncryptedSig.advantage_vesReRand_subgroup_eq_one`,
  `Cslib.Crypto.VerifiablyEncryptedSig.not_vesReRand_indistinguishableWithin_of_not_smul`:
  tight `advantage = 1` non-subgroup separation.
* `Cslib.Crypto.VerifiablyEncryptedSig.succWithin_vesKeyGuessGame`,
  `Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesKeyGuessGame_zero_eq`: tight `(q n)⁻¹`
  key-guessing upper bound and witness.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesUnforge_succWithin_of_reduction_le`: conditional
  `BLS -> VES` concrete reduction step helper.
-/

public section

namespace Cslib.Crypto.VerifiablyEncryptedSig

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section VesConcrete

variable {q : ℕ → ℕ} [∀ n, NeZero (q n)]
variable {G₁ G₂ GT : ℕ → Type*}
variable [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
variable [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
variable [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)]

/-- Concrete game running distinguisher `D` on `Params.reRandDist`. -/
@[expose] noncomputable def vesReRandGame
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkA₁ : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n))
    (D : ∀ n, VES (G₁ n) → PMF Bool) (n : ℕ) : Game :=
  ((P n).reRandDist (pkA₁ n) (ves n)).bind (D n)

/-- Concrete game running distinguisher `D` on `Params.createVESDist`. -/
@[expose] noncomputable def vesCreateVESGame
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (skS : ∀ n, ZMod (q n)) (pkA₁ h : ∀ n, G₁ n)
    (D : ∀ n, VES (G₁ n) → PMF Bool) (n : ℕ) : Game :=
  ((P n).createVESDist (skS n) (pkA₁ n) (h n)).bind (D n)

/-- Exact (`ε = 0`) rerandomization hiding whenever `adjudicate skA ves = skS • h` and
`ves.mu ∈ ⟨g₁⟩`. -/
theorem vesReRand_indistinguishableWithin_of_eq_smul {Resource : Type*}
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (skS skA : ∀ n, ZMod (q n)) (h : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n))
    (hadj : ∀ n, adjudicate (skA n) (ves n) = skS n • h n)
    (hmu : ∀ n, ∃ r₀ : ZMod (q n), (ves n).mu = r₀ • (P n).g₁)
    (Within : ℕ → Resource → (∀ n, VES (G₁ n) → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (vesReRandGame P (fun n => skA n • (P n).g₁) ves)
      (vesCreateVESGame P skS (fun n => skA n • (P n).g₁) h) Within (fun _ _ => 0) := by
  intro n r D _
  have hdist : (P n).reRandDist (skA n • (P n).g₁) (ves n) =
      (P n).createVESDist (skS n) (skA n • (P n).g₁) (h n) :=
    (P n).reRandDist_eq_createVESDist_of_eq_smul (skS n) (skA n) (h n) (hadj n) (hmu n)
  have hgame : vesReRandGame P (fun n => skA n • (P n).g₁) ves D n =
      vesCreateVESGame P skS (fun n => skA n • (P n).g₁) h D n := by
    simp only [vesReRandGame, vesCreateVESGame, hdist]
  rw [hgame, Game.advantage_self]

/-- Exact (`ε = 0`) rerandomization hiding for every valid `VES` in a prime-order cyclic
`LeftNondegenerate` group `G₁`. -/
theorem vesReRand_indistinguishableWithin {Resource : Type*}
    [∀ n, Fact (q n).Prime] [∀ n, Fintype (G₁ n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (hcard : ∀ n, Fintype.card (G₁ n) = q n)
    (hg₁ : ∀ n, (P n).g₁ ≠ 0)
    (hnd : ∀ n, (P n).LeftNondegenerate)
    (skS skA : ∀ n, ZMod (q n)) (h : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n))
    (hver : ∀ n, (P n).verifyVES (skS n • (P n).g₂) (skA n • (P n).g₂) (h n) (ves n))
    (Within : ℕ → Resource → (∀ n, VES (G₁ n) → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (vesReRandGame P (fun n => skA n • (P n).g₁) ves)
      (vesCreateVESGame P skS (fun n => skA n • (P n).g₁) h) Within (fun _ _ => 0) := by
  intro n r D _
  have hdist : (P n).reRandDist (skA n • (P n).g₁) (ves n) =
      (P n).createVESDist (skS n) (skA n • (P n).g₁) (h n) :=
    (P n).reRandDist_eq_createVESDist (hcard n) (hg₁ n) (hnd n) (skS n) (skA n) (h n) (hver n)
  have hgame : vesReRandGame P (fun n => skA n • (P n).g₁) ves D n =
      vesCreateVESGame P skS (fun n => skA n • (P n).g₁) h D n := by
    simp only [vesReRandGame, vesCreateVESGame, hdist]
  rw [hgame, Game.advantage_self]

/-- Deterministic distinguisher testing whether `v.mu ∈ ⟨g₁⟩`. -/
@[expose] noncomputable def vesSubgroupDistinguisher
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (n : ℕ) (v : VES (G₁ n)) : PMF Bool :=
  PMF.pure (decide (∃ r : ZMod (q n), v.mu = r • (P n).g₁))

private theorem vesCreateVESGame_subgroupDistinguisher_eq
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (skS : ∀ n, ZMod (q n)) (pkA₁ h : ∀ n, G₁ n) (n : ℕ) :
    vesCreateVESGame P skS pkA₁ h (vesSubgroupDistinguisher P) n = PMF.pure true := by
  dsimp only [vesCreateVESGame, Params.createVESDist]
  rw [PMF.bind_map]
  dsimp only [Function.comp_def, vesSubgroupDistinguisher]
  have hconst : (fun r : ZMod (q n) => PMF.pure (decide (∃ r₀ : ZMod (q n),
      ((P n).createVES (skS n) (pkA₁ n) (h n) r).mu = r₀ • (P n).g₁))) =
      fun _ => PMF.pure true := funext fun r => congrArg PMF.pure (decide_eq_true ⟨r, rfl⟩)
  rw [hconst, PMF.bind_const]

private theorem vesReRandGame_subgroupDistinguisher_eq
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (pkA₁ : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n)) (n : ℕ)
    (hnot : ∀ r : ZMod (q n), (ves n).mu ≠ r • (P n).g₁) :
    vesReRandGame P pkA₁ ves (vesSubgroupDistinguisher P) n = PMF.pure false := by
  dsimp only [vesReRandGame, Params.reRandDist]
  rw [PMF.bind_map]
  dsimp only [Function.comp_def, vesSubgroupDistinguisher]
  have hconst : (fun r' : ZMod (q n) => PMF.pure (decide (∃ s : ZMod (q n),
      ((P n).reRand (pkA₁ n) r' (ves n)).mu = s • (P n).g₁))) = fun _ => PMF.pure false := by
    funext r'
    refine congrArg PMF.pure (decide_eq_false ?_)
    rintro ⟨s, hs⟩
    apply hnot (s - r')
    dsimp [Params.reRand] at hs
    rw [sub_smul, ← hs]
    abel
  rw [hconst, PMF.bind_const]

/-- Whenever `(ves n).mu ∉ ⟨g₁⟩`, `vesSubgroupDistinguisher` separates `vesReRandGame` from
`vesCreateVESGame` with exact advantage `1`. -/
theorem advantage_vesReRand_subgroup_eq_one
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (skS : ∀ n, ZMod (q n)) (pkA₁ h : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n))
    (n : ℕ) (hnot : ∀ r : ZMod (q n), (ves n).mu ≠ r • (P n).g₁) :
    Game.advantage (vesReRandGame P pkA₁ ves (vesSubgroupDistinguisher P) n)
      (vesCreateVESGame P skS pkA₁ h (vesSubgroupDistinguisher P) n) = 1 := by
  have hreal : vesReRandGame P pkA₁ ves (vesSubgroupDistinguisher P) n = PMF.pure false :=
    vesReRandGame_subgroupDistinguisher_eq P pkA₁ ves n hnot
  have hideal : vesCreateVESGame P skS pkA₁ h (vesSubgroupDistinguisher P) n = PMF.pure true :=
    vesCreateVESGame_subgroupDistinguisher_eq P skS pkA₁ h n
  simp [Game.advantage, Game.succProbability, hreal, hideal]

/-- Non-subgroup separation: if `(ves n).mu ∉ ⟨g₁⟩` and `Within n r (vesSubgroupDistinguisher P)`,
rerandomization hiding fails against `Within` for every `ε n r < 1`. -/
theorem not_vesReRand_indistinguishableWithin_of_not_smul {Resource : Type*}
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (skS : ∀ n, ZMod (q n)) (pkA₁ h : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n))
    (Within : ℕ → Resource → (∀ n, VES (G₁ n) → PMF Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r (vesSubgroupDistinguisher P))
    (hnot : ∀ r₀ : ZMod (q n), (ves n).mu ≠ r₀ • (P n).g₁) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (vesReRandGame P pkA₁ ves)
        (vesCreateVESGame P skS pkA₁ h) Within ε := by
  intro hind
  have hadv := hind n r (vesSubgroupDistinguisher P) hw
  rw [advantage_vesReRand_subgroup_eq_one P skS pkA₁ h ves n hnot] at hadv
  exact absurd hadv (not_le_of_gt hε)

/-- Keyless signer-key guessing game for `VES` over uniform `skS : ZMod (q n)`. -/
@[expose] noncomputable def vesKeyGuessGame
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (pkA₂ : ∀ n, G₂ n) (h : ∀ n, G₁ n) (A : ∀ n, PMF (VES (G₁ n))) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun skS =>
    (A n).map fun ves => decide ((P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves)

private lemma verifyVES_unique_skS {G₁ G₂ GT : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params G₁ G₂ GT q) {pkA₂ : G₂} {h : G₁} (hh : P.pair h P.g₂ ≠ 0)
    (ves : VES G₁) {sk₁ sk₂ : ZMod q}
    (h₁ : P.verifyVES (sk₁ • P.g₂) pkA₂ h ves)
    (h₂ : P.verifyVES (sk₂ • P.g₂) pkA₂ h ves) : sk₁ = sk₂ := by
  by_contra hne
  have hsub : (sk₁ - sk₂) • P.pair h P.g₂ = 0 := by
    rw [Params.verifyVES, LinearMap.map_smul] at h₁ h₂
    have heq := h₁.symm.trans h₂
    have hmul : sk₁ • P.pair h P.g₂ = sk₂ • P.pair h P.g₂ :=
      add_right_cancel heq
    rw [sub_smul, hmul, sub_self]
  have hinv : (sk₁ - sk₂)⁻¹ * (sk₁ - sk₂) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hne)
  have hh0 : P.pair h P.g₂ = 0 := by
    calc P.pair h P.g₂ = (1 : ZMod q) • P.pair h P.g₂ := (one_smul _ _).symm
      _ = ((sk₁ - sk₂)⁻¹ * (sk₁ - sk₂)) • P.pair h P.g₂ := by rw [hinv]
      _ = (sk₁ - sk₂)⁻¹ • ((sk₁ - sk₂) • P.pair h P.g₂) := mul_smul _ _ _
      _ = 0 := by rw [hsub, smul_zero]
  exact hh hh0

/-- Unconditional `(q n)⁻¹` signer-key guessing bound for any randomized `VES` adversary whenever
`pair h g₂ ≠ 0`. -/
theorem succWithin_vesKeyGuessGame {Resource : Type*}
    [∀ n, Fact (q n).Prime] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkA₂ : ∀ n, G₂ n) (h : ∀ n, G₁ n)
    (hh : ∀ n, (P n).pair (h n) (P n).g₂ ≠ 0)
    (Within : ℕ → Resource → (∀ n, PMF (VES (G₁ n))) → Prop) :
    Game.SuccWithin (vesKeyGuessGame P pkA₂ h) Within (fun n _ => (q n : ℝ≥0)⁻¹) := by
  intro n r A _
  have hle : (vesKeyGuessGame P pkA₂ h A n) true ≤ (q n : ℝ≥0∞)⁻¹ := by
    have hinner : ∀ ves : VES (G₁ n),
        (∑' skS : ZMod (q n),
          if (P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves then
            (PMF.uniformOfFintype (ZMod (q n))) skS else 0) ≤ (q n : ℝ≥0∞)⁻¹ := by
      intro ves
      by_cases hex : ∃ sk₀ : ZMod (q n),
          (P n).verifyVES (sk₀ • (P n).g₂) (pkA₂ n) (h n) ves
      · rcases hex with ⟨sk₀, hsk₀⟩
        rw [tsum_eq_single sk₀]
        · simp [hsk₀, PMF.uniformOfFintype_apply, ZMod.card]
        · intro sk hne
          have hnot : ¬ (P n).verifyVES (sk • (P n).g₂) (pkA₂ n) (h n) ves := fun hsk =>
            hne (verifyVES_unique_skS (P n) (hh n) ves hsk hsk₀)
          simp [hnot]
      · have hnot : ∀ skS : ZMod (q n),
            ¬ (P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves :=
          fun skS hsk => hex ⟨skS, hsk⟩
        simp [hnot]
    calc (vesKeyGuessGame P pkA₂ h A n) true
        = ∑' skS : ZMod (q n), (PMF.uniformOfFintype (ZMod (q n))) skS *
            ∑' ves : VES (G₁ n),
              (if (P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves then (A n) ves else 0) := by
          simp only [vesKeyGuessGame, PMF.bind_apply, PMF.map_apply]
          refine tsum_congr fun skS => congrArg _ (tsum_congr fun ves => ?_)
          by_cases hv : (P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves <;> simp [hv]
      _ = ∑' ves : VES (G₁ n), (A n) ves * ∑' skS : ZMod (q n),
            (if (P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves then
              (PMF.uniformOfFintype (ZMod (q n))) skS else 0) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun ves => tsum_congr fun skS => ?_
          by_cases hv : (P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves <;>
            simp [hv, mul_comm]
      _ ≤ ∑' ves : VES (G₁ n), (A n) ves * (q n : ℝ≥0∞)⁻¹ :=
          tsum_le_tsum fun ves => mul_le_mul_of_nonneg_left (hinner ves) zero_le
      _ = (∑' ves : VES (G₁ n), (A n) ves) * (q n : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
      _ = (q n : ℝ≥0∞)⁻¹ := by rw [PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  have hne : (q n : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : (q n).Prime).ne_zero)
  have hnn := ENNReal.toNNReal_mono hne hle
  simpa [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using hnn

/-- Zero-ciphertext adversary `(0, 0)` attaining exact success probability `(q n)⁻¹` in
`vesKeyGuessGame` whenever `pair h g₂ ≠ 0`. -/
@[expose] noncomputable def vesZeroAdversary (n : ℕ) : PMF (VES (G₁ n)) :=
  PMF.pure ⟨0, 0⟩

/-- Tightness witness: `vesZeroAdversary` succeeds in `vesKeyGuessGame` with exact probability
`(q n)⁻¹` when `pair h g₂ ≠ 0`. -/
theorem succProbability_vesKeyGuessGame_zero_eq
    [∀ n, Fact (q n).Prime] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkA₂ : ∀ n, G₂ n) (h : ∀ n, G₁ n)
    (hh : ∀ n, (P n).pair (h n) (P n).g₂ ≠ 0) (n : ℕ) :
    Game.succProbability (vesKeyGuessGame P pkA₂ h vesZeroAdversary n) = (q n : ℝ≥0)⁻¹ := by
  have hprob : (vesKeyGuessGame P pkA₂ h vesZeroAdversary n) true = (q n : ℝ≥0∞)⁻¹ := by
    simp only [vesKeyGuessGame, vesZeroAdversary, PMF.pure_map, PMF.bind_apply]
    have h0 : (P n).verifyVES ((0 : ZMod (q n)) • (P n).g₂) (pkA₂ n) (h n) ⟨0, 0⟩ := by
      simp [Params.verifyVES]
    rw [tsum_eq_single (0 : ZMod (q n))]
    · have h0' : (P n).verifyVES (0 : G₂ n) (pkA₂ n) (h n) ⟨0, 0⟩ := by
        simpa using h0
      simp [PMF.pure_apply, h0', PMF.uniformOfFintype_apply, ZMod.card]
    · intro sk hne
      have hnot : ¬ (P n).verifyVES (sk • (P n).g₂) (pkA₂ n) (h n) ⟨0, 0⟩ := fun hsk =>
        hne (verifyVES_unique_skS (P n) (hh n) ⟨0, 0⟩ hsk h0)
      simp [hnot]
  rw [Game.succProbability, hprob]
  simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Keyless `VES` unforgeability game under known adjudicator key `skA • g₂`. -/
@[expose] noncomputable def vesUnforgeGame
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (pkS : ∀ n, G₂ n) (skA : ∀ n, ZMod (q n)) (h : ∀ n, G₁ n)
    (A : ∀ n, PMF (VES (G₁ n))) (n : ℕ) : Game :=
  (A n).map fun ves => decide ((P n).verifyVES (pkS n) (skA n • (P n).g₂) (h n) ves)

/-- Keyless `BLS` unforgeability game for message digest `h`. -/
@[expose] noncomputable def blsForgeGame
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (pkS : ∀ n, G₂ n) (h : ∀ n, G₁ n)
    (B : ∀ n, PMF (G₁ n)) (n : ℕ) : Game :=
  (B n).map fun σ => decide ((P n).verifyBLS (pkS n) (h n) σ)

/-- BLS signature extractor induced by adjudicating `A`'s `VES` output with `skA`. -/
@[expose] noncomputable def vesAdjudicateAdversary
    (skA : ∀ n, ZMod (q n)) (A : ∀ n, PMF (VES (G₁ n))) (n : ℕ) : PMF (G₁ n) :=
  (A n).map (adjudicate (skA n))

omit [∀ n, NeZero (q n)] in
/-- Conditional concrete reduction step helper (`#5285`, `#11120`): if the adjudicated adversary
`vesAdjudicateAdversary skA A` succeeds in `blsForgeGame P pkS h` within `ε`, then `A` succeeds
in `vesUnforgeGame P pkS skA h` within `ε`. -/
theorem vesUnforge_succWithin_of_reduction_le {Resource : Type*}
    [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkS : ∀ n, G₂ n) (skA : ∀ n, ZMod (q n)) (h : ∀ n, G₁ n)
    (Within : ℕ → Resource → (∀ n, PMF (VES (G₁ n))) → Prop)
    (BLSWithin : ℕ → Resource → (∀ n, PMF (G₁ n)) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hstep : ∀ n r A, Within n r A → BLSWithin n r (vesAdjudicateAdversary skA A))
    (hbls : Game.SuccWithin (blsForgeGame P pkS h) BLSWithin ε) :
    Game.SuccWithin (vesUnforgeGame P pkS skA h) Within ε := by
  intro n r A hw
  have hle : (vesUnforgeGame P pkS skA h A n) true ≤
      (blsForgeGame P pkS h (vesAdjudicateAdversary skA A) n) true := by
    simp only [vesUnforgeGame, blsForgeGame, vesAdjudicateAdversary, PMF.map_apply, PMF.map_comp]
    refine tsum_le_tsum fun ves => ?_
    by_cases hv : (P n).verifyVES (pkS n) (skA n • (P n).g₂) (h n) ves
    · have hσ := (P n).verifyBLS_adjudicate_of_verifyVES hv
      simp [hv, hσ]
    · simp [hv]
  have hnn := ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) hle
  exact hnn.trans (hbls n r (vesAdjudicateAdversary skA A) (hstep n r A hw))

end VesConcrete

end Cslib.Crypto.VerifiablyEncryptedSig
