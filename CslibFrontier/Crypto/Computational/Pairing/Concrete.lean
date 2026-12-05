/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig
public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Computational.BonehFranklinIBE
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security for pairing-based primitives

This module lifts the exact algebraic and `PMF` facts of five pairing-based schemes into the
concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` framework of
`CslibFrontier.Crypto.Game.Concrete`, without modifying existing source files.

Statistical hiding, uniformity, uniqueness, re-randomization, and signing-soundness statements
hold with error `0` against every resource predicate `Within`, so they need no hardness
assumption; key-oblivious prediction and wrong-key decryption give explicit `1 / q`,
`1 / (q - 1)`, and `1 / ((q - 1) * q)` bounds with `ℕ`-indexed growing-family asymptotic
recovery; each statistical claim is paired with a refutation showing that the bound fails once
the relevant non-degeneracy hypothesis is dropped. The Boneh–Boyen statement is a concrete
event split of forgery into key recovery and a fresh strong Diffie–Hellman solution.

## Scope

* The Boneh–Boyen forgery experiment models the signing transcript as the message/salt list
  declared by the adversary; signing oracles and the `q`-SDH simulator are not modeled.
* The Dodis–Yampolskiy, Boneh–Boyen, and BBS+ prediction bounds are for key-oblivious
  predictors that do not see signing oracles or public keys.
* Boneh–Franklin is covered through the uniformity of the first ciphertext component and the
  failure of decryption under a mismatched key; full IND-ID-CPA under BDH is out of scope.

## Main definitions

* `Cslib.Crypto.PairingConcrete.sampleGame`, `Cslib.Crypto.PairingConcrete.eqTest`,
  `Cslib.Crypto.PairingConcrete.predictFamilyGame`,
  `Cslib.Crypto.PairingConcrete.supportFailGame`: one-sample distinguishing, family-indexed
  prediction, and support-soundness experiments.
* `Cslib.Crypto.PairingConcrete.ibeHeaderDist`, `Cslib.Crypto.PairingConcrete.ibeWrongKeyGame`,
  `Cslib.Crypto.PairingConcrete.ibeWrongKeyFamilyGame`: Boneh–Franklin ciphertext header
  distribution and wrong-key decryption experiments.
* `Cslib.Crypto.PairingConcrete.vrfUniquenessGame`,
  `Cslib.Crypto.PairingConcrete.vrfInputValueDist`, `Cslib.Crypto.PairingConcrete.vrfValueDist`,
  `Cslib.Crypto.PairingConcrete.vrfPredictGame`: Dodis–Yampolskiy uniqueness, uniformity, and
  prediction experiments.
* `Cslib.Crypto.PairingConcrete.psCommitDist`, `Cslib.Crypto.PairingConcrete.psRerandDist`,
  `Cslib.Crypto.PairingConcrete.psRerandVerifyGame`,
  `Cslib.Crypto.PairingConcrete.bbsCommitDist`: Pointcheval–Sanders and BBS+ commitment and
  re-randomization distributions and experiments.
* `Cslib.Crypto.PairingConcrete.BBForgeOut`, `Cslib.Crypto.PairingConcrete.bbGame`,
  `Cslib.Crypto.PairingConcrete.bbForgeEvent`, `Cslib.Crypto.PairingConcrete.bbKeyRecEvent`,
  `Cslib.Crypto.PairingConcrete.bbSDHEvent`: Boneh–Boyen forgery, key-recovery and fresh SDH
  experiments.

## Main results

* `Cslib.Crypto.PairingConcrete.indistinguishableWithin_sampleGame_of_eq`,
  `Cslib.Crypto.PairingConcrete.indistinguishable_sampleGame_of_eq`,
  `Cslib.Crypto.PairingConcrete.not_indistinguishableWithin_sampleGame_of_lt`,
  `Cslib.Crypto.PairingConcrete.succWithin_predictFamilyGame_of_le`,
  `Cslib.Crypto.PairingConcrete.indistinguishable_predictFamilyGame_of_negligible`,
  `Cslib.Crypto.PairingConcrete.succWithin_supportFailGame_of_mem_support`: generic zero-error,
  min-entropy prediction, support-soundness, and refutation transfers.
* `Cslib.Crypto.PairingConcrete.indistinguishableWithin_ibeHeader`,
  `Cslib.Crypto.PairingConcrete.not_indistinguishableWithin_ibeHeader_of_g₁_eq_zero`,
  `Cslib.Crypto.PairingConcrete.succWithin_ibeWrongKeyGame`,
  `Cslib.Crypto.PairingConcrete.succWithin_ibeWrongKeyFamilyGame`,
  `Cslib.Crypto.PairingConcrete.indistinguishable_ibeWrongKeyFamilyGame`.
* `Cslib.Crypto.PairingConcrete.succWithin_vrfUniquenessGame`,
  `Cslib.Crypto.PairingConcrete.indistinguishableWithin_vrfInputValue`,
  `Cslib.Crypto.PairingConcrete.indistinguishableWithin_vrfValue`,
  `Cslib.Crypto.PairingConcrete.succWithin_vrfPredictGame`,
  `Cslib.Crypto.PairingConcrete.indistinguishable_vrfPredictFamilyGame`,
  `Cslib.Crypto.PairingConcrete.not_succWithin_vrfPredictGame_of_target_eq_zero`.
* `Cslib.Crypto.PairingConcrete.indistinguishableWithin_psCommit`,
  `Cslib.Crypto.PairingConcrete.indistinguishableWithin_psRerand`,
  `Cslib.Crypto.PairingConcrete.indistinguishableWithin_psRerandVerify`,
  `Cslib.Crypto.PairingConcrete.indistinguishableWithin_bbsCommit`,
  `Cslib.Crypto.PairingConcrete.not_indistinguishableWithin_bbsCommit_of_h₀_eq_zero`,
  `Cslib.Crypto.PairingConcrete.succWithin_bbsSignVerifyFail`,
  `Cslib.Crypto.PairingConcrete.succWithin_bbsSignPredict`.
* `Cslib.Crypto.PairingConcrete.succProbability_bbForge_le`,
  `Cslib.Crypto.PairingConcrete.succWithin_bbForgeGame`,
  `Cslib.Crypto.PairingConcrete.succWithin_bbFullSignVerifyFail`,
  `Cslib.Crypto.PairingConcrete.succWithin_bbFullSignPredict`.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004.
* Dan Boneh and Matthew Franklin, *Identity-Based Encryption from the Weil Pairing*, CRYPTO 2001.
* Yevgeniy Dodis and Aleksandr Yampolskiy, *A Verifiable Random Function with Short Proofs and
  Keys*, PKC 2005.
* David Pointcheval and Olivier Sanders, *Short Randomizable Signatures*, CT-RSA 2016.
* Man Ho Au, Willy Susilo and Yi Mu, *Constant-Size Dynamic k-TAA*, SCN 2006.
-/

public section

namespace Cslib.Crypto.PairingConcrete

open Cslib.Crypto.Game Cslib.Probability
open scoped NNReal ENNReal

/-! ### One-sample distinguishing, prediction, and support-soundness experiments -/

/-- The experiment in which the distinguisher `D n` receives one sample of `X n`. -/
@[expose] noncomputable def sampleGame {α : Type} (X : ℕ → PMF α) (D : ℕ → α → PMF Bool)
    (n : ℕ) : Game :=
  (X n).bind (D n)

/-- The distinguisher that outputs `true` exactly on the point `a n`. -/
@[expose] noncomputable def eqTest {α : Type} [DecidableEq α] (a : ℕ → α) :
    ℕ → α → PMF Bool :=
  fun n x => PMF.pure (decide (x = a n))

/-- Equal sample distributions give zero concrete advantage for every resource predicate. -/
theorem indistinguishableWithin_sampleGame_of_eq {α Resource : Type} {X Y : ℕ → PMF α}
    (h : ∀ n, X n = Y n) (Within : ℕ → Resource → (ℕ → α → PMF Bool) → Prop) :
    IndistinguishableWithin (sampleGame X) (sampleGame Y) Within (fun _ _ => 0) := by
  intro n _ D _
  simp only [sampleGame, h n, advantage_self, le_refl]

/-- Asymptotic recovery: equal sample distributions are indistinguishable for every adversary
class. -/
theorem indistinguishable_sampleGame_of_eq {α : Type} {X Y : ℕ → PMF α} (h : ∀ n, X n = Y n)
    (Admissible : (ℕ → α → PMF Bool) → Prop) :
    Indistinguishable (sampleGame X) (sampleGame Y) Admissible := by
  intro D _
  simp only [sampleGame, h, advantage_self]
  exact negligible_zero

/-- The point test succeeds with exactly the mass of its point. -/
theorem succProbability_sampleGame_eqTest {α : Type} [DecidableEq α] (X : ℕ → PMF α)
    (a : ℕ → α) (n : ℕ) :
    succProbability (sampleGame X (eqTest a) n) = (X n (a n)).toNNReal := by
  unfold succProbability sampleGame eqTest
  rw [PMF.bind_apply, tsum_eq_single (a n)]
  · simp
  · intro x hx
    simp [hx]

/-- **Point-test refutation**: if `X n` puts more mass than `Y n` on `a n` by more than `ε n ()`,
then the two sample experiments are not `ε`-indistinguishable for unbounded distinguishers. -/
theorem not_indistinguishableWithin_sampleGame_of_lt {α : Type}
    {X Y : ℕ → PMF α} {ε : ℕ → Unit → ℝ≥0} (a : ℕ → α) (n : ℕ)
    (hlt : ε n () < (X n (a n)).toNNReal - (Y n (a n)).toNNReal) :
    ¬ IndistinguishableWithin (sampleGame X) (sampleGame Y) (fun _ _ _ => True) ε := by
  classical
  intro h
  have hle := h n () (eqTest a) trivial
  rw [advantage, NNReal.nndist_eq, succProbability_sampleGame_eqTest,
    succProbability_sampleGame_eqTest] at hle
  exact absurd (hlt.trans_le (le_max_left _ _)) (not_lt.mpr hle)

/-- Family-indexed prediction experiment: at security parameter `n`, the predictor outputs a guess
in `α n` and wins when a fresh draw from `X n` equals its guess. -/
@[expose] noncomputable def predictFamilyGame {α : ℕ → Type} [∀ n, DecidableEq (α n)]
    (X : ∀ n, PMF (α n)) (A : ∀ n, PMF (α n)) (n : ℕ) : Game :=
  (A n).bind fun g => (X n).map fun v => decide (v = g)

private theorem bind_apply_le_of_le {α : Type} (p : PMF α) (f : α → PMF Bool) {c : ℝ≥0∞}
    (h : ∀ a, f a true ≤ c) : p.bind f true ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * f a true ≤ ∑' a, p a * c :=
        CompleteLattice.summable.tsum_le_tsum (fun a => by gcongr; exact h a)
          CompleteLattice.summable
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Min-entropy prediction bound**: if every outcome of `X n` has probability at most `ε n r`,
then every predictor guesses a fresh draw from `X n` with probability at most `ε n r`. -/
theorem succWithin_predictFamilyGame_of_le {α : ℕ → Type} {Resource : Type}
    [∀ n, DecidableEq (α n)] {X : ∀ n, PMF (α n)}
    {Within : ℕ → Resource → (∀ n, PMF (α n)) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hmax : ∀ n r x, X n x ≤ (ε n r : ℝ≥0∞)) :
    SuccWithin (predictFamilyGame X) Within ε := by
  intro n r A _
  have hle : predictFamilyGame X A n true ≤ (ε n r : ℝ≥0∞) := by
    refine bind_apply_le_of_le _ _ fun g => ?_
    rw [PMF.map_apply, tsum_eq_single g fun v hv => by simp [hv]]
    simpa using hmax n r g
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe (ε n r))

/-- **Asymptotic prediction recovery**: if the maximum point mass of `X n` is bounded by a
negligible function `ε n`, then `predictFamilyGame X` is indistinguishable from `PMF.pure false`
for every adversary class. -/
theorem indistinguishable_predictFamilyGame_of_negligible {α : ℕ → Type}
    [∀ n, DecidableEq (α n)] {X : ∀ n, PMF (α n)} {ε : ℕ → ℝ≥0}
    (hmax : ∀ n x, X n x ≤ (ε n : ℝ≥0∞)) (hneg : Negligible ε)
    (Admissible : (∀ n, PMF (α n)) → Prop) :
    Indistinguishable (predictFamilyGame X) (fun _ _ => PMF.pure false) Admissible := by
  refine Indistinguishable.of_negligible_succProbability fun A _ => ?_
  have hconc := succWithin_predictFamilyGame_of_le (Within := fun _ (_ : Unit) _ => True)
    (ε := fun n _ => ε n) (fun n _ x => hmax n x)
  exact negligible_of_le hneg fun n => hconc n () A trivial

/-- Support-soundness failure experiment: draws `x ← X A n` and wins when `pred A n x` is
`false`. -/
@[expose] noncomputable def supportFailGame {α Adversary : Type} (X : Adversary → ℕ → PMF α)
    (pred : Adversary → ℕ → α → Bool) (A : Adversary) (n : ℕ) : Game :=
  (X A n).map fun x => !(pred A n x)

/-- **Zero-error support soundness**: if every element in the support of `X A n` satisfies
`pred A n`, then `supportFailGame X pred` succeeds with probability `0`. -/
theorem succWithin_supportFailGame_of_mem_support {α Adversary Resource : Type}
    {X : Adversary → ℕ → PMF α} {pred : Adversary → ℕ → α → Bool}
    {Within : ℕ → Resource → Adversary → Prop}
    (hsupp : ∀ n r A, Within n r A → ∀ x ∈ (X A n).support, pred A n x = true) :
    SuccWithin (supportFailGame X pred) Within (fun _ _ => 0) := by
  intro n r A hw
  have hzero : supportFailGame X pred A n true = 0 := by
    rw [supportFailGame, PMF.map_apply, tsum_eq_zero_iff]
    intro x
    by_cases hx : x ∈ (X A n).support
    · simp [hsupp n r A hw x hx]
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  simp [succProbability, hzero]

/-! ### Boneh–Franklin identity-based encryption -/

section BonehFranklin

open BonehFranklinIBE

variable {q : ℕ} {G₁ G₂ GT : Type} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT]

/-- Distribution of the first Boneh–Franklin ciphertext component `r • g₁` for uniform `r`. -/
@[expose] noncomputable def ibeHeaderDist [Fact q.Prime] (P : Params q G₁ G₂ GT) {M : Type}
    [Add M] (H : GT → M) (pk : G₁) (qid : G₂) (m : M) : PMF G₁ :=
  (PMF.uniformOfFintype (ZMod q)).map fun r => (P.encrypt H pk qid r m).u

/-- Zero-error uniformity of the Boneh–Franklin ciphertext header when `g₁ ≠ 0` and
`|G₁| = q`. -/
theorem indistinguishableWithin_ibeHeader [Fact q.Prime] [Fintype G₁] (P : Params q G₁ G₂ GT)
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0) {M : Type} [Add M] (H : GT → M) (pk : G₁)
    (qid : G₂) (m : M) {Resource : Type} (Within : ℕ → Resource → (ℕ → G₁ → PMF Bool) → Prop) :
    IndistinguishableWithin (sampleGame fun _ => ibeHeaderDist P H pk qid m)
      (sampleGame fun _ => PMF.uniformOfFintype G₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_sampleGame_of_eq
    (fun _ => P.map_encrypt_u_uniform hcard hg₁ H pk qid m) Within

/-- With the degenerate generator `g₁ = 0` the header is the constant `0`. -/
theorem ibeHeaderDist_of_g₁_eq_zero [Fact q.Prime] (P : Params q G₁ G₂ GT) (hg : P.g₁ = 0)
    {M : Type} [Add M] (H : GT → M) (pk : G₁) (qid : G₂) (m : M) :
    ibeHeaderDist P H pk qid m = PMF.pure 0 := by
  have hconst : (fun r : ZMod q => (P.encrypt H pk qid r m).u) = Function.const _ 0 :=
    funext fun r => by simp [Params.encrypt, hg]
  rw [ibeHeaderDist, hconst, PMF.map_const]

/-- **Degeneracy refutation**: with `g₁ = 0`, the header is distinguishable from uniform with
advantage `1 - 1 / |G₁|`. -/
theorem not_indistinguishableWithin_ibeHeader_of_g₁_eq_zero [Fact q.Prime] [Fintype G₁]
    (P : Params q G₁ G₂ GT) (hg : P.g₁ = 0) {M : Type} [Add M] (H : GT → M)
    (pk : G₁) (qid : G₂) (m : M) {ε : ℕ → Unit → ℝ≥0} (n : ℕ)
    (hlt : ε n () < 1 - (Fintype.card G₁ : ℝ≥0)⁻¹) :
    ¬ IndistinguishableWithin (sampleGame fun _ => ibeHeaderDist P H pk qid m)
      (sampleGame fun _ => PMF.uniformOfFintype G₁) (fun _ _ _ => True) ε := by
  refine not_indistinguishableWithin_sampleGame_of_lt (fun _ => 0) n ?_
  simpa [ibeHeaderDist_of_g₁_eq_zero P hg, PMF.pure_apply, PMF.uniformOfFintype_apply] using hlt

/-- Wrong-key decryption experiment: an adversary fixing a decryption key `sk` and message `m`
wins when decryption of a fresh encryption of `m` returns `m`. -/
@[expose] noncomputable def ibeWrongKeyGame [Fact q.Prime] (P : Params q G₁ G₂ GT) {M : Type}
    [AddGroup M] [DecidableEq M] (H : GT → M) (pk : G₁) (qid : G₂) (A : ℕ → G₂ × M)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun r =>
    decide (P.decrypt H (A n).1 (P.encrypt H pk qid r (A n).2) = (A n).2)

private theorem succProbability_ibeWrongKey_le [Fact q.Prime] (P : Params q G₁ G₂ GT) {M : Type}
    [AddGroup M] [DecidableEq M] {H : GT → M} (hH : Function.Injective H) (pk : G₁) (qid : G₂)
    {sk : G₂} (hsk : P.pair P.g₁ sk ≠ P.pair pk qid) (m : M) :
    succProbability ((PMF.uniformOfFintype (ZMod q)).map fun r =>
        decide (P.decrypt H sk (P.encrypt H pk qid r m) = m)) ≤ (q : ℝ≥0)⁻¹ := by
  have hle : ((PMF.uniformOfFintype (ZMod q)).map fun r =>
      decide (P.decrypt H sk (P.encrypt H pk qid r m) = m)) true ≤ (q : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply]
    calc _ ≤ ∑' r : ZMod q, if r = 0 then PMF.uniformOfFintype (ZMod q) r else 0 := by
          refine CompleteLattice.summable.tsum_le_tsum (fun r => ?_) CompleteLattice.summable
          by_cases hr : r = 0
          · simp only [hr, ↓reduceIte]
            split_ifs <;> simp
          · have hne := P.decrypt_encrypt_ne_of_pair_ne hH hsk hr m
            simp [hr, hne]
      _ = (q : ℝ≥0∞)⁻¹ := by simp [PMF.uniformOfFintype_apply, ZMod.card]
  calc succProbability _ ≤ ((q : ℝ≥0∞)⁻¹).toNNReal :=
        ENNReal.toNNReal_mono
          (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Fact.out : q.Prime).ne_zero)) hle
    _ = (q : ℝ≥0)⁻¹ := by rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Wrong-key decryption bound**: for an injective key-derivation hash, an adversary whose key
fails the pairing check `pair g₁ sk = pair pk qid` recovers the message with probability at most
`1 / q` (only the randomness `r = 0` can succeed). -/
theorem succWithin_ibeWrongKeyGame [Fact q.Prime] (P : Params q G₁ G₂ GT) {M : Type}
    [AddGroup M] [DecidableEq M] {H : GT → M} (hH : Function.Injective H) (pk : G₁) (qid : G₂) :
    SuccWithin (ibeWrongKeyGame P H pk qid)
      (fun n (_ : Unit) A => P.pair P.g₁ (A n).1 ≠ P.pair pk qid)
      (fun _ _ => (q : ℝ≥0)⁻¹) := fun n _ A hA =>
  succProbability_ibeWrongKey_le P hH pk qid hA (A n).2

/-- Family-indexed wrong-key decryption experiment over security-parameter-indexed prime-order
pairing groups `G₁ n`, `G₂ n`, `GT n` of order `q n`. -/
@[expose] noncomputable def ibeWrongKeyFamilyGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT M : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, AddCommGroup (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, Module (ZMod (q n)) (G₂ n)] [∀ n, Module (ZMod (q n)) (GT n)]
    [∀ n, AddGroup (M n)] [∀ n, DecidableEq (M n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (H : ∀ n, GT n → M n)
    (pk : ∀ n, G₁ n) (qid : ∀ n, G₂ n) (A : ∀ n, G₂ n × M n) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q n))).map fun r =>
    decide ((P n).decrypt (H n) (A n).1 ((P n).encrypt (H n) (pk n) (qid n) r (A n).2) = (A n).2)

/-- Concrete `1 / q n` wrong-key decryption bound for an `ℕ`-indexed pairing family. -/
theorem succWithin_ibeWrongKeyFamilyGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT M : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, AddCommGroup (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, Module (ZMod (q n)) (G₂ n)] [∀ n, Module (ZMod (q n)) (GT n)]
    [∀ n, AddGroup (M n)] [∀ n, DecidableEq (M n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) {H : ∀ n, GT n → M n}
    (hH : ∀ n, Function.Injective (H n)) (pk : ∀ n, G₁ n) (qid : ∀ n, G₂ n) :
    SuccWithin (ibeWrongKeyFamilyGame P H pk qid)
      (fun n (_ : Unit) A => (P n).pair (P n).g₁ (A n).1 ≠ (P n).pair (pk n) (qid n))
      (fun n _ => (q n : ℝ≥0)⁻¹) := fun n _ A hA =>
  succProbability_ibeWrongKey_le (P n) (hH n) (pk n) (qid n) hA (A n).2

/-- **Growing-family asymptotic recovery** for wrong-key decryption: whenever `1 / q n` is
negligible, every adversary whose key fails the pairing check at every `n` has negligible
decryption probability. -/
theorem indistinguishable_ibeWrongKeyFamilyGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT M : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, AddCommGroup (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, Module (ZMod (q n)) (G₂ n)] [∀ n, Module (ZMod (q n)) (GT n)]
    [∀ n, AddGroup (M n)] [∀ n, DecidableEq (M n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) {H : ∀ n, GT n → M n}
    (hH : ∀ n, Function.Injective (H n)) (pk : ∀ n, G₁ n) (qid : ∀ n, G₂ n)
    (hq : Negligible fun n => (q n : ℝ≥0)⁻¹) :
    Indistinguishable (ibeWrongKeyFamilyGame P H pk qid) (fun _ _ => PMF.pure false)
      (fun A => ∀ n, (P n).pair (P n).g₁ (A n).1 ≠ (P n).pair (pk n) (qid n)) :=
  Indistinguishable.of_negligible_succProbability fun A hA =>
    negligible_of_le hq fun n =>
      succWithin_ibeWrongKeyFamilyGame P hH pk qid n () A (hA n)

end BonehFranklin

/-! ### Dodis–Yampolskiy verifiable random function -/

section DodisYampolskiy

open DodisYampolskiyVRF

variable {q : ℕ} {G₁ G₂ GT : Type} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod q) G₁] [Module (ZMod q) G₂] [Module (ZMod q) GT]

/-- Uniqueness experiment: on public key `pk = s n • g₂` the adversary outputs an input and two
value/proof pairs, and wins when both verify but differ. -/
@[expose] noncomputable def vrfUniquenessGame [DecidableEq G₁] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (s : ℕ → ZMod q)
    (A : ℕ → G₂ → PMF (ZMod q × (GT × G₁) × (GT × G₁))) (n : ℕ) : Game :=
  (A n (P.pk (s n))).map fun (x, (y₁, π₁), (y₂, π₂)) =>
    decide (P.verify (P.pk (s n)) x y₁ π₁ ∧ P.verify (P.pk (s n)) x y₂ π₂ ∧
      (y₁, π₁) ≠ (y₂, π₂))

/-- **Zero-error uniqueness**: under left non-degeneracy and `target ≠ 0`, no adversary, on any
key schedule `s`, produces two distinct verifying outputs. -/
theorem succWithin_vrfUniquenessGame [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (hnd : P.LeftNondegenerate) (hz : P.target ≠ 0) (s : ℕ → ZMod q)
    {Resource : Type}
    (Within : ℕ → Resource → (ℕ → G₂ → PMF (ZMod q × (GT × G₁) × (GT × G₁))) → Prop) :
    SuccWithin (vrfUniquenessGame P s) Within (fun _ _ => 0) := by
  intro n _ A _
  have hconst : (fun (o : ZMod q × (GT × G₁) × (GT × G₁)) =>
      match o with
      | (x, (y₁, π₁), (y₂, π₂)) =>
          decide (P.verify (P.pk (s n)) x y₁ π₁ ∧ P.verify (P.pk (s n)) x y₂ π₂ ∧
            (y₁, π₁) ≠ (y₂, π₂))) = Function.const _ false := by
    funext ⟨x, ⟨y₁, π₁⟩, ⟨y₂, π₂⟩⟩
    simp only [Function.const_apply, decide_eq_false_iff_not, not_and, ne_eq, not_not]
    intro h₁ h₂
    obtain ⟨rfl, rfl⟩ := P.verify_unique hnd hz (s n) x h₁ h₂
    rfl
  simp only [vrfUniquenessGame]
  rw [hconst, PMF.map_const]
  simp only [succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, le_refl]

/-- Distribution of the VRF value for fixed secret `s` under a uniform admissible input `x`. -/
@[expose] noncomputable def vrfInputValueDist [Fact q.Prime] (P : Params q G₁ G₂ GT)
    (s : ZMod q) : PMF GT :=
  (PMF.uniformOfFinset (validInputs s) (validInputs_nonempty s)).map (P.eval s)

/-- **Zero-error output uniformity over inputs**: for any fixed secret key `s`, the VRF value on
a uniform admissible input is exactly uniform on the nonzero target span `⟨target⟩ \ {0}`. -/
theorem indistinguishableWithin_vrfInputValue [Fact q.Prime] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (hz : P.target ≠ 0) (s : ZMod q) {Resource : Type}
    (Within : ℕ → Resource → (ℕ → GT → PMF Bool) → Prop) :
    IndistinguishableWithin (sampleGame fun _ => vrfInputValueDist P s)
      (sampleGame fun _ => PMF.uniformOfFinset P.nonzeroTargetSpan P.nonzeroTargetSpan_nonempty)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_sampleGame_of_eq (fun _ => P.map_eval_validInputs hz s) Within

/-- Distribution of the VRF value at input `x` under a uniform admissible secret key. -/
@[expose] noncomputable def vrfValueDist [Fact q.Prime] (P : Params q G₁ G₂ GT) (x : ZMod q) :
    PMF GT :=
  (PMF.uniformOfFinset (validInputs x) (validInputs_nonempty x)).map fun s => P.eval s x

/-- **Zero-error output uniformity over secret keys**: the VRF value at any input is exactly
uniform on the nonzero target span `⟨target⟩ \ {0}`. -/
theorem indistinguishableWithin_vrfValue [Fact q.Prime] [DecidableEq GT] (P : Params q G₁ G₂ GT)
    (hz : P.target ≠ 0) (x : ZMod q) {Resource : Type}
    (Within : ℕ → Resource → (ℕ → GT → PMF Bool) → Prop) :
    IndistinguishableWithin (sampleGame fun _ => vrfValueDist P x)
      (sampleGame fun _ => PMF.uniformOfFinset P.nonzeroTargetSpan P.nonzeroTargetSpan_nonempty)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_sampleGame_of_eq (fun _ => P.map_eval_validSecrets hz x) Within

/-- Key-oblivious prediction experiment: a predictor that does not see the public key guesses the
VRF value at input `x`. -/
@[expose] noncomputable def vrfPredictGame [Fact q.Prime] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (x : ZMod q) : (ℕ → PMF GT) → ℕ → Game :=
  predictFamilyGame (α := fun _ => GT) (fun _ => vrfValueDist P x)

private theorem vrfValueDist_le [Fact q.Prime] [Fintype GT]
    (P : Params q G₁ G₂ GT) (hq : Fintype.card GT = q) (hz : P.target ≠ 0) (x : ZMod q)
    (y : GT) : vrfValueDist P x y ≤ ((((q - 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hq1 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt
  have hcard : P.nonzeroTargetSpan.card = q - 1 := by
    rw [P.nonzeroTargetSpan_eq_erase_zero hq hz, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hq]
  rw [vrfValueDist, P.map_eval_validSecrets hz x, PMF.uniformOfFinset_apply, hcard,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hq1), ENNReal.coe_natCast]
  split_ifs <;> simp

/-- **Prediction bound** `1 / (q - 1)`: with `|GT| = q` and `target ≠ 0`, a predictor that does
not see the public key guesses the VRF value with probability at most `1 / (q - 1)`. -/
theorem succWithin_vrfPredictGame [Fact q.Prime] [Fintype GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (hq : Fintype.card GT = q) (hz : P.target ≠ 0) (x : ZMod q)
    {Resource : Type} (Within : ℕ → Resource → (ℕ → PMF GT) → Prop) :
    SuccWithin (vrfPredictGame P x) Within (fun _ _ => ((q - 1 : ℕ) : ℝ≥0)⁻¹) :=
  succWithin_predictFamilyGame_of_le fun _ _ y => vrfValueDist_le P hq hz x y

/-- **Growing-family asymptotic recovery** for VRF prediction: over an `ℕ`-indexed prime-order
pairing family whose target group has order `q n` with `1 / (q n - 1)` negligible, key-oblivious
prediction is asymptotically indistinguishable from `PMF.pure false`. -/
theorem indistinguishable_vrfPredictFamilyGame {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    {G₁ G₂ GT : ℕ → Type} [∀ n, AddCommGroup (G₁ n)] [∀ n, AddCommGroup (G₂ n)]
    [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    [∀ n, Module (ZMod (q n)) (G₂ n)] [∀ n, Module (ZMod (q n)) (GT n)]
    [∀ n, Fintype (GT n)] [∀ n, DecidableEq (GT n)]
    (P : ∀ n, Params (q n) (G₁ n) (G₂ n) (GT n)) (hcard : ∀ n, Fintype.card (GT n) = q n)
    (hz : ∀ n, (P n).target ≠ 0) (x : ∀ n, ZMod (q n))
    (hq : Negligible fun n => ((q n - 1 : ℕ) : ℝ≥0)⁻¹)
    (Admissible : (∀ n, PMF (GT n)) → Prop) :
    Indistinguishable (predictFamilyGame fun n => vrfValueDist (P n) (x n))
      (fun _ _ => PMF.pure false) Admissible :=
  indistinguishable_predictFamilyGame_of_negligible
    (fun n y => vrfValueDist_le (P n) (hcard n) (hz n) (x n) y) hq Admissible

/-- **Degenerate-target refutation**: with `target = 0` the VRF value is constantly `0`, so the
constant predictor wins with probability `1` and no error below `1` is achievable. -/
theorem not_succWithin_vrfPredictGame_of_target_eq_zero [Fact q.Prime] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (hz : P.target = 0) (x : ZMod q) {ε : ℕ → Unit → ℝ≥0} (n : ℕ)
    (hlt : ε n () < 1) :
    ¬ SuccWithin (vrfPredictGame P x) (fun _ _ _ => True) ε := by
  intro h
  have hconst : (fun v : GT => decide (v = 0)) ∘ (fun s => P.eval s x) =
      Function.const _ true := funext fun s => by simp [Params.eval, hz]
  have hgame : vrfPredictGame P x (fun _ => PMF.pure 0) n = PMF.pure true := by
    rw [vrfPredictGame, predictFamilyGame, PMF.pure_bind, vrfValueDist, PMF.map_comp, hconst,
      PMF.map_const]
  have hle := h n () (fun _ => PMF.pure 0) trivial
  rw [hgame] at hle
  simp only [succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact absurd hlt (not_lt.mpr hle)

end DodisYampolskiy

/-! ### Pointcheval–Sanders and BBS+ commitments, re-randomization, and signing -/

section Commitments

variable {q r : ℕ} {G₁ G₂ GT : Type} [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT]

/-- Distribution of the Pointcheval–Sanders blind-signing commitment to `m` with
`Y₁ i = y i • g₁` and uniform blinding scalar. -/
@[expose] noncomputable def psCommitDist [NeZero q] (g₁ : G₁) (y m : Fin r → ZMod q) : PMF G₁ :=
  (PMF.uniformOfFintype (ZMod q)).map fun s =>
    PointchevalSandersSig.commit g₁ (fun i => y i • g₁) s m

/-- **Zero-error commitment hiding** for Pointcheval–Sanders: commitments to any two message
vectors are identically distributed. -/
theorem indistinguishableWithin_psCommit [NeZero q] (g₁ : G₁) (y m₀ m₁ : Fin r → ZMod q)
    {Resource : Type} (Within : ℕ → Resource → (ℕ → G₁ → PMF Bool) → Prop) :
    IndistinguishableWithin (sampleGame fun _ => psCommitDist g₁ y m₀)
      (sampleGame fun _ => psCommitDist g₁ y m₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_sampleGame_of_eq
    (fun _ => (PointchevalSandersSig.map_commit g₁ y m₀).trans
      (PointchevalSandersSig.map_commit g₁ y m₁).symm) Within

/-- Distribution of a Pointcheval–Sanders signature re-randomized by a uniform unit. -/
@[expose] noncomputable def psRerandDist [Fact q.Prime] (s : PointchevalSandersSig.Sig G₁) :
    PMF (PointchevalSandersSig.Sig G₁) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).map fun t : (ZMod q)ˣ =>
    PointchevalSandersSig.rerand (t : ZMod q) s

/-- **Zero-error unlinkability** for Pointcheval–Sanders: re-randomizations of any two valid
signatures on the same message are identically distributed. -/
theorem indistinguishableWithin_psRerand [Fact q.Prime]
    (P : PointchevalSandersSig.Params q G₁ G₂ GT)
    (hnd : ∀ a : G₁, P.pair a P.g₂ = 0 → a = 0) {g₁ : G₁}
    (hgen : ∀ a : G₁, ∃ u : ZMod q, a = u • g₁) (sk : PointchevalSandersSig.SecretKey q r)
    (m : Fin r → ZMod q) {s s' : PointchevalSandersSig.Sig G₁}
    (hs : P.Verify (P.publicKey sk) m s) (hs' : P.Verify (P.publicKey sk) m s')
    {Resource : Type}
    (Within : ℕ → Resource → (ℕ → PointchevalSandersSig.Sig G₁ → PMF Bool) → Prop) :
    IndistinguishableWithin (sampleGame fun _ => psRerandDist (q := q) s)
      (sampleGame fun _ => psRerandDist (q := q) s') Within (fun _ _ => 0) :=
  indistinguishableWithin_sampleGame_of_eq
    (fun _ => P.map_rerand_eq_map_rerand hnd hgen sk m hs hs') Within

/-- Re-randomization verification experiment: uniformly re-randomizes the signature chosen by `A`
and outputs the verification bit. -/
@[expose] noncomputable def psRerandVerifyGame [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (P : PointchevalSandersSig.Params q G₁ G₂ GT) (pk : PointchevalSandersSig.PublicKey G₂ r)
    (m : Fin r → ZMod q) (A : ℕ → PointchevalSandersSig.Sig G₁) (n : ℕ) : Game :=
  (psRerandDist (q := q) (A n)).map fun s' => decide (P.Verify pk m s')

/-- **Zero-error verification invariance** under re-randomization: verifying a uniformly
re-randomized Pointcheval–Sanders signature has the same outcome distribution as verifying the
original signature. -/
theorem indistinguishableWithin_psRerandVerify [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (P : PointchevalSandersSig.Params q G₁ G₂ GT) (pk : PointchevalSandersSig.PublicKey G₂ r)
    (m : Fin r → ZMod q) {Resource : Type}
    (Within : ℕ → Resource → (ℕ → PointchevalSandersSig.Sig G₁) → Prop) :
    IndistinguishableWithin (psRerandVerifyGame P pk m)
      (fun A n => PMF.pure (decide (P.Verify pk m (A n)))) Within (fun _ _ => 0) := by
  intro n _ A _
  have hconst : (fun s' => decide (P.Verify pk m s')) ∘
      (fun t : (ZMod q)ˣ => PointchevalSandersSig.rerand (t : ZMod q) (A n)) =
      Function.const _ (decide (P.Verify pk m (A n))) :=
    funext fun t => by simp [P.verify_rerand_iff t.ne_zero]
  rw [psRerandVerifyGame, psRerandDist, PMF.map_comp, hconst, PMF.map_const, advantage_self]

/-- Distribution of the BBS+ message commitment `g₀ + s • h₀ + ∑ m i • h i` for uniform `s`. -/
@[expose] noncomputable def bbsCommitDist [Fact q.Prime] (params : BBSPlusSig.Params G₁ G₂ GT q r)
    (m : Fin r → ZMod q) : PMF G₁ :=
  (PMF.uniformOfFintype (ZMod q)).map fun s => BBSPlusSig.msgCommit params s m

/-- **Zero-error commitment hiding** for BBS+: with `h₀ ≠ 0` and `|G₁| = q`, commitments to any
two message vectors are identically (uniformly) distributed. -/
theorem indistinguishableWithin_bbsCommit [Fact q.Prime] [Fintype G₁]
    (params : BBSPlusSig.Params G₁ G₂ GT q r) (hh₀ : params.h₀ ≠ 0)
    (hcard : Fintype.card G₁ = q) (m₀ m₁ : Fin r → ZMod q) {Resource : Type}
    (Within : ℕ → Resource → (ℕ → G₁ → PMF Bool) → Prop) :
    IndistinguishableWithin (sampleGame fun _ => bbsCommitDist params m₀)
      (sampleGame fun _ => bbsCommitDist params m₁) Within (fun _ _ => 0) :=
  indistinguishableWithin_sampleGame_of_eq
    (fun _ => (BBSPlusSig.map_msgCommit_eq params hh₀ hcard m₀).trans
      (BBSPlusSig.map_msgCommit_eq params hh₀ hcard m₁).symm) Within

/-- **Degenerate-blinding refutation** for BBS+: with `h₀ = 0`, commitments are deterministic,
so two message vectors with different commitments are distinguished with advantage `1`. -/
theorem not_indistinguishableWithin_bbsCommit_of_h₀_eq_zero [Fact q.Prime]
    (params : BBSPlusSig.Params G₁ G₂ GT q r) (hh₀ : params.h₀ = 0) {m₀ m₁ : Fin r → ZMod q}
    (hne : BBSPlusSig.msgCommit params 0 m₀ ≠ BBSPlusSig.msgCommit params 0 m₁)
    {ε : ℕ → Unit → ℝ≥0} (n : ℕ) (hlt : ε n () < 1) :
    ¬ IndistinguishableWithin (sampleGame fun _ => bbsCommitDist params m₀)
      (sampleGame fun _ => bbsCommitDist params m₁) (fun _ _ _ => True) ε := by
  have hdet : ∀ m, bbsCommitDist params m = PMF.pure (BBSPlusSig.msgCommit params 0 m) := by
    intro m
    have hconst : (fun s : ZMod q => BBSPlusSig.msgCommit params s m) =
        Function.const _ (BBSPlusSig.msgCommit params 0 m) :=
      funext fun s => by simp [BBSPlusSig.msgCommit, hh₀]
    rw [bbsCommitDist, hconst, PMF.map_const]
  refine not_indistinguishableWithin_sampleGame_of_lt
    (fun _ => BBSPlusSig.msgCommit params 0 m₀) n ?_
  simpa [hdet, PMF.pure_apply, hne] using hlt

/-- **Zero-error probabilistic signing completeness** for BBS+: no message-choosing adversary
causes an honest signature sampled from `BBSPlusSig.signDist` to fail `BBSPlusSig.Verify`. -/
theorem succWithin_bbsSignVerifyFail [Fact q.Prime] [DecidableEq GT]
    (params : BBSPlusSig.Params G₁ G₂ GT q r) (x : ZMod q) {Resource : Type}
    (Within : ℕ → Resource → (ℕ → Fin r → ZMod q) → Prop) :
    SuccWithin
      (supportFailGame (fun A n => BBSPlusSig.signDist params x (A n))
        (fun A n sig => decide (BBSPlusSig.Verify params (x • params.g₂) (A n) sig)))
      Within (fun _ _ => 0) :=
  succWithin_supportFailGame_of_mem_support fun n _ A _ sig hsig =>
    decide_eq_true (BBSPlusSig.verify_of_mem_support_signDist params x (A n) sig hsig)

/-- **Uniformity / prediction bound** `1 / ((q - 1) * q)` for BBS+ signatures: every predictor
guesses a fresh signature from `BBSPlusSig.signDist params x m` with probability at most
`1 / ((q - 1) * q)`. -/
theorem succWithin_bbsSignPredict [Fact q.Prime] [DecidableEq G₁]
    (params : BBSPlusSig.Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    {Resource : Type} (Within : ℕ → Resource → (ℕ → PMF (BBSPlusSig.Sig G₁ q)) → Prop) :
    SuccWithin
      (predictFamilyGame (α := fun _ => BBSPlusSig.Sig G₁ q) fun _ =>
        BBSPlusSig.signDist params x m)
      Within (fun _ _ => (((q - 1) * q : ℕ) : ℝ≥0)⁻¹) := by
  have hpos : (q - 1) * q ≠ 0 :=
    Nat.mul_ne_zero (Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt) (Fact.out : q.Prime).ne_zero
  refine succWithin_predictFamilyGame_of_le fun _ _ sig => ?_
  by_cases hmem : sig ∈ (BBSPlusSig.signDist params x m).support
  · obtain ⟨e, s, hxe, rfl⟩ := (BBSPlusSig.mem_support_signDist_iff params x m sig).mp hmem
    rw [BBSPlusSig.signDist_apply_signVal params x m e s hxe,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr hpos), ENNReal.coe_natCast]
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

end Commitments

/-! ### Boneh–Boyen signatures: forgery split and probabilistic signing -/

section BonehBoyen

open BonehBoyenSig

variable {q : ℕ} {G₁ G₂ GT : Type} [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT]

/-- Output of a Boneh–Boyen forger: declared message/salt transcript, target message, and forged
signature. -/
abbrev BBForgeOut (G₁ : Type) (q : ℕ) : Type :=
  Finset (ZMod q × ZMod q) × ZMod q × FullSig G₁ q

/-- Joint distribution of keys `(x, y)` and forger output on public key `(x • g₂, y • g₂)`. -/
@[expose] noncomputable def bbJoint (g₂ : G₂) (keys : ℕ → PMF (ZMod q × ZMod q))
    (A : ℕ → G₂ × G₂ → PMF (BBForgeOut G₁ q)) (n : ℕ) :
    PMF ((ZMod q × ZMod q) × BBForgeOut G₁ q) :=
  (keys n).bind fun k => (A n (k.1 • g₂, k.2 • g₂)).map fun o => (k, o)

/-- Boneh–Boyen experiment for a Boolean event on keys and forger output. -/
@[expose] noncomputable def bbGame (event : ZMod q × ZMod q → BBForgeOut G₁ q → Bool)
    (g₂ : G₂) (keys : ℕ → PMF (ZMod q × ZMod q)) (A : ℕ → G₂ × G₂ → PMF (BBForgeOut G₁ q))
    (n : ℕ) : Game :=
  (bbJoint g₂ keys A n).map fun ko => event ko.1 ko.2

/-- Forgery event: the signature verifies and its message/salt pair is fresh. -/
@[expose] def bbForgeEvent [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁)
    (g₂ : G₂) : ZMod q × ZMod q → BBForgeOut G₁ q → Bool
  | (x, y), (Q, m, s) =>
      decide (fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s ∧ (m, s.salt) ∉ Q)

/-- Key-recovery event: an exponent collision with a transcript entry recovers `y`. -/
@[expose] def bbKeyRecEvent : ZMod q × ZMod q → BBForgeOut G₁ q → Bool
  | (_, y), (Q, m, s) =>
      decide (∃ p ∈ Q, s.salt ≠ p.2 ∧ recoverY m s.salt p.1 p.2 = y)

/-- Fresh SDH event: `c = m + y * salt` is outside the transcript exponents and
`(x + c) • sig = g₁` with `x + c ≠ 0`. -/
@[expose] def bbSDHEvent [DecidableEq G₁] (g₁ : G₁) :
    ZMod q × ZMod q → BBForgeOut G₁ q → Bool
  | (x, y), (Q, m, s) =>
      decide (x + (m + y * s.salt) ≠ 0 ∧
        (m + y * s.salt) ∉ Q.image (fun p => p.1 + y * p.2) ∧
        (x + (m + y * s.salt)) • s.sig = g₁)

private theorem map_apply_true_le_add {β : Type} (J : PMF β) (f g h : β → Bool)
    (himp : ∀ a, f a = true → g a = true ∨ h a = true) :
    J.map f true ≤ J.map g true + J.map h true := by
  simp only [PMF.map_apply]
  rw [← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  refine CompleteLattice.summable.tsum_le_tsum (fun a => ?_) CompleteLattice.summable
  by_cases hf : f a = true
  · rcases himp a hf with hg | hh
    · simp only [hf, hg, ↓reduceIte]
      exact le_self_add
    · simp only [hf, hh, ↓reduceIte]
      exact le_add_self
  · simp [hf]

/-- **Concrete forgery split**: the Boneh–Boyen forgery probability is at most the key-recovery
probability plus the fresh SDH probability of the same forger. -/
theorem succProbability_bbForge_le [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0)
    (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0) (keys : ℕ → PMF (ZMod q × ZMod q))
    (A : ℕ → G₂ × G₂ → PMF (BBForgeOut G₁ q)) (n : ℕ) :
    succProbability (bbGame (bbForgeEvent pair g₁ g₂) g₂ keys A n) ≤
      succProbability (bbGame bbKeyRecEvent g₂ keys A n) +
        succProbability (bbGame (bbSDHEvent g₁) g₂ keys A n) := by
  have hle := map_apply_true_le_add (bbJoint g₂ keys A n)
    (fun ko => bbForgeEvent pair g₁ g₂ ko.1 ko.2) (fun ko => bbKeyRecEvent ko.1 ko.2)
    (fun ko => bbSDHEvent g₁ ko.1 ko.2) fun ⟨⟨x, y⟩, ⟨Q, m, s⟩⟩ hf => by
      simp only [bbForgeEvent, decide_eq_true_eq] at hf
      rcases sdh_or_keyRecovery_of_forgery pair g₁ g₂ hz hnondeg hf.1 hf.2 with hk | hs
      · exact Or.inl (decide_eq_true hk)
      · exact Or.inr (decide_eq_true ⟨hs.1, hs.2.1, hs.2.2.1⟩)
  unfold succProbability bbGame
  rw [← ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
    PMF.apply_ne_top _ _⟩) hle

/-- **Concrete Boneh–Boyen security from key recovery and SDH**: if every admissible forger
recovers `y` with probability at most `εKey` and solves a fresh SDH instance with probability at
most `εSDH`, then it forges with probability at most `εKey + εSDH`. -/
theorem succWithin_bbForgeGame [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0)
    (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0) (keys : ℕ → PMF (ZMod q × ZMod q))
    {Resource : Type} {Within : ℕ → Resource → (ℕ → G₂ × G₂ → PMF (BBForgeOut G₁ q)) → Prop}
    {εKey εSDH : ℕ → Resource → ℝ≥0}
    (hkey : SuccWithin (bbGame bbKeyRecEvent g₂ keys) Within εKey)
    (hsdh : SuccWithin (bbGame (bbSDHEvent g₁) g₂ keys) Within εSDH) :
    SuccWithin (bbGame (bbForgeEvent pair g₁ g₂) g₂ keys) Within
      (fun n r => εKey n r + εSDH n r) := fun n r A hw =>
  (succProbability_bbForge_le pair g₁ g₂ hz hnondeg keys A n).trans
    (add_le_add (hkey n r A hw) (hsdh n r A hw))

/-- **Zero-error probabilistic signing completeness** for full Boneh–Boyen: no message-choosing
adversary causes an honest signature sampled from `fullSignProb` to fail `fullVerify`. -/
theorem succWithin_bbFullSignVerifyFail [Fact q.Prime] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {x y : ZMod q} (hy : y ≠ 0)
    {Resource : Type} (Within : ℕ → Resource → (ℕ → ZMod q) → Prop) :
    SuccWithin
      (supportFailGame (fun A n => ProbComp.eval (fullSignProb g₁ x y (A n) hy))
        (fun A n s => decide (fullVerify pair g₁ g₂ (x • g₂) (y • g₂) (A n) s)))
      Within (fun _ _ => 0) :=
  succWithin_supportFailGame_of_mem_support fun _ _ _ _ _ hs =>
    decide_eq_true (fullVerify_of_mem_support_fullSignProb pair g₁ g₂ hy hs)

/-- **Uniformity / prediction bound** `1 / (q - 1)` for full Boneh–Boyen signatures: every
predictor guesses a fresh signature from `fullSignProb g₁ x y m hy` with probability at most
`1 / (q - 1)`. -/
theorem succWithin_bbFullSignPredict [Fact q.Prime] [DecidableEq G₁] (g₁ : G₁) {x y m : ZMod q}
    (hy : y ≠ 0) {Resource : Type} (Within : ℕ → Resource → (ℕ → PMF (FullSig G₁ q)) → Prop) :
    SuccWithin
      (predictFamilyGame (α := fun _ => FullSig G₁ q) fun _ =>
        ProbComp.eval (fullSignProb g₁ x y m hy))
      Within (fun _ _ => ((q - 1 : ℕ) : ℝ≥0)⁻¹) := by
  have hq1 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt
  refine succWithin_predictFamilyGame_of_le fun _ _ s => ?_
  by_cases hmem : s ∈ (ProbComp.eval (fullSignProb g₁ x y m hy)).support
  · obtain ⟨hsalt, hs⟩ := (mem_support_fullSignProb_iff g₁ hy s).mp hmem
    rw [hs, eval_fullSignProb_apply_mem g₁ hy hsalt,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr hq1), ENNReal.coe_natCast]
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

end BonehBoyen

end Cslib.Crypto.PairingConcrete
