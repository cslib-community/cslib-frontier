/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete rerandomization-hiding, key-guessing, and BLS-reduction bounds for BGLS VES

Builds concrete hiding, key-guessing, and randomized-key adjudication reduction bounds over
`Cslib.Crypto.VerifiablyEncryptedSig`:

1. **Exact (`ε = 0`) rerandomization hiding (`vesReRand_indistinguishableWithin_of_eq_smul`,
   `vesReRand_indistinguishableWithin`):**
   Every `VES` ciphertext generated with `μ ∈ ⟨g₁⟩` and `adjudicate skA ves = skS • h` (and every
   valid `VES` in a prime-order cyclic `LeftNondegenerate` group `G₁`) has exact zero
   distinguishing advantage between `reRandDist` and `createVESDist` against any resource class.
2. **Non-subgroup hiding refutation (`advantage_vesReRand_subgroup_eq_one`):**
   Explicit subgroup-membership distinguisher `vesSubgroupDistinguisher` achieves exact advantage
   `1` whenever `ves.mu ∉ ⟨g₁⟩`, proving the `μ ∈ ⟨g₁⟩` / prime-order cyclicity condition is
   necessary for `< 1` hiding.
3. **Unconditional key-guessing bound and tightness witness (`succProbability_vesKeyGuessGame_le`,
   `succWithin_vesKeyGuessGame`, `succProbability_vesKeyGuessGame_zero_eq`):**
   Over uniform `skS : ZMod (q n)` (`[Fact (q n).Prime]`), any keyless `VES` adversary succeeds
   against `verifyVES` with probability at most `(q n)⁻¹` whenever `pair h g₂ ≠ 0`, and the zero
   ciphertext `(0, 0)` achieves exact success probability `(q n)⁻¹`.
4. **Pointwise randomized-key VES -> BLS unforgeability inequality
   (`succProbability_vesKeyedUnforgeGame_le`):**
   Drawing `skS` uniformly from `ZMod (q n)` and handing `pkS = skS • (P n).g₂` to the adversary,
   `vesKeyedUnforgeGame` success probability is bounded pointwise by `blsKeyedForgeGame` success
   probability for `vesAdjudicateAdversary skA A` (`verifyBLS_adjudicate_of_verifyVES`).

## Scope

Fixed-group-family concrete `PMF` games; polynomial-time Turing encodings (`IsPPT`) and full
multi-query chosen-message / co-CDH signing oracles are formalized separately in
`CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security` and out of scope here
(`#5285`, `#11120`).

## Main definitions

* `Cslib.Crypto.VerifiablyEncryptedSig.vesReRandGame`,
  `Cslib.Crypto.VerifiablyEncryptedSig.vesCreateVESGame`,
  `Cslib.Crypto.VerifiablyEncryptedSig.vesSubgroupDistinguisher`: concrete rerandomization-hiding
  games and subgroup test.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesKeyGuessGame`,
  `Cslib.Crypto.VerifiablyEncryptedSig.vesZeroAdversary`: uniform signer-key guessing game and
  matching tightness witness.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesKeyedUnforgeGame`,
  `Cslib.Crypto.VerifiablyEncryptedSig.blsKeyedForgeGame`,
  `Cslib.Crypto.VerifiablyEncryptedSig.vesAdjudicateAdversary`: randomized-key VES/BLS
  unforgeability games and adjudication reduction map.

## Main results

* `Cslib.Crypto.VerifiablyEncryptedSig.vesReRand_indistinguishableWithin_of_eq_smul`,
  `Cslib.Crypto.VerifiablyEncryptedSig.vesReRand_indistinguishableWithin`: exact `0`-advantage
  rerandomization hiding.
* `Cslib.Crypto.VerifiablyEncryptedSig.advantage_vesReRand_subgroup_eq_one`: tight `advantage = 1`
  non-subgroup separation.
* `Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesKeyGuessGame_le`,
  `Cslib.Crypto.VerifiablyEncryptedSig.succWithin_vesKeyGuessGame`,
  `Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesKeyGuessGame_zero_eq`: tight `(q n)⁻¹`
  key-guessing upper bound and witness.
* `Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesKeyedUnforgeGame_le`: pointwise
  `BLS -> VES` unforgeability inequality under uniform `skS`.
-/

public section

namespace Cslib.Crypto.VerifiablyEncryptedSig

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

section VesConcrete

variable {q : ℕ → ℕ}
variable {G₁ G₂ GT : ℕ → Type*}
variable [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
variable [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
variable [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)]

/-- Concrete game running distinguisher `D` on `Params.reRandDist`. -/
noncomputable def vesReRandGame [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkA₁ : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n))
    (D : ∀ n, VES (G₁ n) → PMF Bool) (n : ℕ) : Game :=
  ((P n).reRandDist (pkA₁ n) (ves n)).bind (D n)

/-- Unfolding equation for `vesReRandGame`. -/
theorem vesReRandGame_eq [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkA₁ : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n))
    (D : ∀ n, VES (G₁ n) → PMF Bool) (n : ℕ) :
    vesReRandGame P pkA₁ ves D n = ((P n).reRandDist (pkA₁ n) (ves n)).bind (D n) := by
  simp only [vesReRandGame]

/-- Concrete game running distinguisher `D` on `Params.createVESDist`. -/
noncomputable def vesCreateVESGame [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (skS : ∀ n, ZMod (q n)) (pkA₁ h : ∀ n, G₁ n)
    (D : ∀ n, VES (G₁ n) → PMF Bool) (n : ℕ) : Game :=
  ((P n).createVESDist (skS n) (pkA₁ n) (h n)).bind (D n)

/-- Unfolding equation for `vesCreateVESGame`. -/
theorem vesCreateVESGame_eq [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (skS : ∀ n, ZMod (q n)) (pkA₁ h : ∀ n, G₁ n)
    (D : ∀ n, VES (G₁ n) → PMF Bool) (n : ℕ) :
    vesCreateVESGame P skS pkA₁ h D n =
      ((P n).createVESDist (skS n) (pkA₁ n) (h n)).bind (D n) := by
  simp only [vesCreateVESGame]

/-- Exact (`ε = 0`) rerandomization hiding whenever `adjudicate skA ves = skS • h` and
`ves.mu ∈ ⟨g₁⟩`. -/
theorem vesReRand_indistinguishableWithin_of_eq_smul {Resource : Type*} [∀ n, NeZero (q n)]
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
  rw [vesReRandGame_eq, vesCreateVESGame_eq, hdist, Game.advantage_self]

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
      (vesCreateVESGame P skS (fun n => skA n • (P n).g₁) h) Within (fun _ _ => 0) :=
  vesReRand_indistinguishableWithin_of_eq_smul P skS skA h ves
    (fun n => (P n).adjudicate_eq_sign_of_verifyVES (hnd n) (hver n))
    (fun n => ((ZMod.smul_left_bijective_of_card_eq (hcard n) (hg₁ n)).surjective
      (ves n).mu).imp fun _ => Eq.symm)
    Within

/-- Deterministic distinguisher testing whether `v.mu ∈ ⟨g₁⟩`. -/
@[expose] noncomputable def vesSubgroupDistinguisher [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (n : ℕ) (v : VES (G₁ n)) : PMF Bool :=
  PMF.pure (decide (∃ r : ZMod (q n), v.mu = r • (P n).g₁))

private theorem vesCreateVESGame_subgroupDistinguisher_eq [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (skS : ∀ n, ZMod (q n)) (pkA₁ h : ∀ n, G₁ n) (n : ℕ) :
    vesCreateVESGame P skS pkA₁ h (vesSubgroupDistinguisher P) n = PMF.pure true := by
  rw [vesCreateVESGame_eq, Params.createVESDist, PMF.bind_map]
  dsimp only [Function.comp_def, vesSubgroupDistinguisher]
  have hconst : (fun r : ZMod (q n) => PMF.pure (decide (∃ r₀ : ZMod (q n),
      ((P n).createVES (skS n) (pkA₁ n) (h n) r).mu = r₀ • (P n).g₁))) =
      fun _ => PMF.pure true := funext fun r => congrArg PMF.pure (decide_eq_true ⟨r, rfl⟩)
  rw [hconst, PMF.bind_const]

private theorem vesReRandGame_subgroupDistinguisher_eq [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (G₁ n)]
    (pkA₁ : ∀ n, G₁ n) (ves : ∀ n, VES (G₁ n)) (n : ℕ)
    (hnot : ∀ r : ZMod (q n), (ves n).mu ≠ r • (P n).g₁) :
    vesReRandGame P pkA₁ ves (vesSubgroupDistinguisher P) n = PMF.pure false := by
  rw [vesReRandGame_eq, Params.reRandDist, PMF.bind_map]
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
theorem advantage_vesReRand_subgroup_eq_one [∀ n, NeZero (q n)]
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

/-- Keyless signer-key guessing game for `VES` over uniform `skS : ZMod (q n)`. -/
noncomputable def vesKeyGuessGame [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (pkA₂ : ∀ n, G₂ n) (h : ∀ n, G₁ n) (A : ∀ n, PMF (VES (G₁ n))) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun skS =>
    (A n).map fun ves => decide ((P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves)

/-- Unfolding equation for `vesKeyGuessGame`. -/
theorem vesKeyGuessGame_eq [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (pkA₂ : ∀ n, G₂ n) (h : ∀ n, G₁ n) (A : ∀ n, PMF (VES (G₁ n))) (n : ℕ) :
    vesKeyGuessGame P pkA₂ h A n =
      (PMF.uniformOfFintype (ZMod (q n))).bind fun skS =>
        (A n).map fun ves => decide ((P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ves) := by
  simp only [vesKeyGuessGame]

private lemma verifyVES_unique_skS {G₁ G₂ GT : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params G₁ G₂ GT q) {pkA₂ : G₂} {h : G₁} (hh : P.pair h P.g₂ ≠ 0)
    (ves : VES G₁) {sk₁ sk₂ : ZMod q}
    (h₁ : P.verifyVES (sk₁ • P.g₂) pkA₂ h ves)
    (h₂ : P.verifyVES (sk₂ • P.g₂) pkA₂ h ves) : sk₁ = sk₂ := by
  rw [Params.verifyVES, LinearMap.map_smul] at h₁ h₂
  exact smul_left_injective (ZMod q) hh (add_right_cancel (h₁.symm.trans h₂))

/-- Pointwise `(q n)⁻¹` signer-key guessing bound for any randomized `VES` adversary whenever
`pair h g₂ ≠ 0`. -/
theorem succProbability_vesKeyGuessGame_le
    [∀ n, Fact (q n).Prime] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkA₂ : ∀ n, G₂ n) (h : ∀ n, G₁ n)
    (hh : ∀ n, (P n).pair (h n) (P n).g₂ ≠ 0)
    (A : ∀ n, PMF (VES (G₁ n))) (n : ℕ) :
    Game.succProbability (vesKeyGuessGame P pkA₂ h A n) ≤ (q n : ℝ≥0)⁻¹ := by
  have hle : (vesKeyGuessGame P pkA₂ h A n) true ≤ (q n : ℝ≥0∞)⁻¹ := by
    rw [vesKeyGuessGame_eq]
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    dsimp only [Function.comp_def]
    refine Probability.PMF.bind_apply_le_on_support _ fun ves _ => ?_
    refine (Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun sk₁ h₁ sk₂ h₂ =>
      verifyVES_unique_skS (P n) (hh n) ves (of_decide_eq_true h₁)
        (of_decide_eq_true h₂)).trans_eq ?_
    rw [ZMod.card]
  have hne : (q n : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : (q n).Prime).ne_zero)
  simpa [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono hne hle

/-- Unconditional `(q n)⁻¹` signer-key guessing `Game.SuccWithin` bound whenever `pair h g₂ ≠ 0`. -/
theorem succWithin_vesKeyGuessGame {Resource : Type*}
    [∀ n, Fact (q n).Prime] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (pkA₂ : ∀ n, G₂ n) (h : ∀ n, G₁ n)
    (hh : ∀ n, (P n).pair (h n) (P n).g₂ ≠ 0)
    (Within : ℕ → Resource → (∀ n, PMF (VES (G₁ n))) → Prop) :
    Game.SuccWithin (vesKeyGuessGame P pkA₂ h) Within (fun n _ => (q n : ℝ≥0)⁻¹) :=
  fun n _ A _ => succProbability_vesKeyGuessGame_le P pkA₂ h hh A n

/-- Zero-ciphertext adversary `⟨0, 0⟩` attaining exact success probability `(q n)⁻¹` in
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
  have h0 : (P n).verifyVES ((0 : ZMod (q n)) • (P n).g₂) (pkA₂ n) (h n) ⟨0, 0⟩ := by
    simp [Params.verifyVES]
  have hiff (skS : ZMod (q n)) :
      (P n).verifyVES (skS • (P n).g₂) (pkA₂ n) (h n) ⟨0, 0⟩ ↔ 0 = skS :=
    ⟨fun hsk => (verifyVES_unique_skS (P n) (hh n) ⟨0, 0⟩ hsk h0).symm,
     fun hs => hs ▸ h0⟩
  have hprob : (vesKeyGuessGame P pkA₂ h vesZeroAdversary n) true = (q n : ℝ≥0∞)⁻¹ := by
    simp only [vesKeyGuessGame_eq, vesZeroAdversary, PMF.pure_map, hiff]
    rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]
  rw [Game.succProbability, hprob, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Keyless randomized-key `VES` unforgeability game drawing `skS ← ZMod (q n)`, passing
`pkS = skS • g₂` to `A`, and verifying under `(pkS, skA • g₂, h)`. -/
noncomputable def vesKeyedUnforgeGame [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (skA : ∀ n, ZMod (q n)) (h : ∀ n, G₁ n)
    (A : ∀ n, G₂ n → PMF (VES (G₁ n))) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun skS =>
    (A n (skS • (P n).g₂)).map fun ves =>
      decide ((P n).verifyVES (skS • (P n).g₂) (skA n • (P n).g₂) (h n) ves)

/-- Unfolding equation for `vesKeyedUnforgeGame`. -/
theorem vesKeyedUnforgeGame_eq [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (skA : ∀ n, ZMod (q n)) (h : ∀ n, G₁ n)
    (A : ∀ n, G₂ n → PMF (VES (G₁ n))) (n : ℕ) :
    vesKeyedUnforgeGame P skA h A n =
      (PMF.uniformOfFintype (ZMod (q n))).bind fun skS =>
        (A n (skS • (P n).g₂)).map fun ves =>
          decide ((P n).verifyVES (skS • (P n).g₂) (skA n • (P n).g₂) (h n) ves) := by
  simp only [vesKeyedUnforgeGame]

/-- Keyless randomized-key `BLS` unforgeability game drawing `skS ← ZMod (q n)`, passing
`pkS = skS • g₂` to `B`, and verifying under `(pkS, h)`. -/
noncomputable def blsKeyedForgeGame [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (h : ∀ n, G₁ n) (B : ∀ n, G₂ n → PMF (G₁ n)) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).bind fun skS =>
    (B n (skS • (P n).g₂)).map fun σ =>
      decide ((P n).verifyBLS (skS • (P n).g₂) (h n) σ)

/-- Unfolding equation for `blsKeyedForgeGame`. -/
theorem blsKeyedForgeGame_eq [∀ n, NeZero (q n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n)) [∀ n, DecidableEq (GT n)]
    (h : ∀ n, G₁ n) (B : ∀ n, G₂ n → PMF (G₁ n)) (n : ℕ) :
    blsKeyedForgeGame P h B n =
      (PMF.uniformOfFintype (ZMod (q n))).bind fun skS =>
        (B n (skS • (P n).g₂)).map fun σ =>
          decide ((P n).verifyBLS (skS • (P n).g₂) (h n) σ) := by
  simp only [blsKeyedForgeGame]

/-- BLS signature extractor induced by adjudicating `A`'s `VES` output with `skA`. -/
@[expose] noncomputable def vesAdjudicateAdversary
    (skA : ∀ n, ZMod (q n)) (A : ∀ n, G₂ n → PMF (VES (G₁ n)))
    (n : ℕ) (pkS : G₂ n) : PMF (G₁ n) :=
  (A n pkS).map (adjudicate (skA n))

/-- Pointwise randomized-key `BLS -> VES` unforgeability inequality: for uniform `skS ← ZMod (q n)`,
`vesKeyedUnforgeGame` success probability is at most `blsKeyedForgeGame` success probability for
`vesAdjudicateAdversary skA A`. -/
theorem succProbability_vesKeyedUnforgeGame_le [∀ n, NeZero (q n)]
    [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n))
    (skA : ∀ n, ZMod (q n)) (h : ∀ n, G₁ n)
    (A : ∀ n, G₂ n → PMF (VES (G₁ n))) (n : ℕ) :
    Game.succProbability (vesKeyedUnforgeGame P skA h A n) ≤
      Game.succProbability (blsKeyedForgeGame P h (vesAdjudicateAdversary skA A) n) := by
  refine Game.succProbability_mono ?_
  rw [vesKeyedUnforgeGame_eq, blsKeyedForgeGame_eq]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun skS _ => ?_
  simp only [vesAdjudicateAdversary, PMF.map_comp, Function.comp_def]
  refine Probability.PMF.map_true_mono _ fun ves _ hves => ?_
  rw [decide_eq_true_eq] at hves ⊢
  exact (P n).verifyBLS_adjudicate_of_verifyVES hves

end VesConcrete

end Cslib.Crypto.VerifiablyEncryptedSig
