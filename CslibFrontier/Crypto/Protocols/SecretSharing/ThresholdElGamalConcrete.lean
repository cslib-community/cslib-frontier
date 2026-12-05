/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Data.Fintype.Prod

/-!
# Concrete Security of Multi-Dealer DKG and Threshold ElGamal

This module establishes finite-parameter `Game.IndistinguishableWithin` and `Game.SuccWithin`
bounds, exact zero-loss reductions, strict-PPT `sampleExp` reductions to `PrimeOrderGroupFamily`
IND-CPA / DDH, and matching threshold-sharpness attacks over
`CslibFrontier/Crypto/Protocols/SecretSharing/ThresholdElGamal.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.DKGTranscriptDistinguisher`:
  adversary targeting the joint `(sk, T-shares)` output of multi-dealer Shamir DKG.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.dkgRealTranscriptGame`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.dkgIdealTranscriptGame`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.dkgReconstructDistinguisher`:
  real and ideal joint-key/share games plus the `t + 1` Shamir reconstruction distinguisher.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.ThresholdElGamalAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdElGamalMsgCPAGame`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdToElGamalAdversary`:
  threshold-corrupted ElGamal IND-CPA experiment and its `sampleExp`-simulated strict-PPT
  reduction to single-party ElGamal IND-CPA (`PrimeOrderGroupFamily.elGamalMsgCPAGameOn`) and DDH.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecryptCorrectDistinguisher`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecryptCorruptTest`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal.thresholdDecryptRandomFaultGame`:
  authorized threshold decryption distinguisher and randomized additive share-fault game.

## Main results

* `ThresholdElGamal.indistinguishableWithin_dkgTranscript`,
  `ThresholdElGamal.indistinguishableWithin_dkgCondShares`:
  exact `0`-error multi-dealer DKG `(sk, T-shares)` and `(T-shares | sk = sk₀)` secrecy under
  any `{Within}` enforcing `coalition.card ≤ params.threshold`.
* `ThresholdElGamal.advantage_dkgTranscript_reconstruct_eq`,
  `ThresholdElGamal.not_indistinguishableWithin_dkgTranscript_of_authorized`:
  exact `1 - 1 / |F|` break for any authorized coalition `Shamir.authorized params T`.
* `ThresholdElGamal.indistinguishableWithin_thresholdElGamal_of_elGamal`,
  `ThresholdElGamal.advantage_thresholdElGamalMsgCPAGame_le_ddh_add`,
  `ThresholdElGamal.DDH.thresholdElGamalCPA`:
  zero-loss reduction to ideal single-party ElGamal CPA, finite-`n` `sampleExp` + DDH bound
  `ddhAdv(false) + ddhAdv(true) + 2 * k / 2 ^ n`, and asymptotic `DDH ⇒ ThresholdElGamalCPA`.
* `ThresholdElGamal.not_indistinguishableWithin_thresholdDecrypt_of_authorized`,
  `ThresholdElGamal.not_succWithin_thresholdDecrypt_corrupt_of_ne_zero`,
  `ThresholdElGamal.succProbability_thresholdDecryptRandomFaultGame_eq`:
  advantage-`1` authorized decryption distinction and exact `1 - 1 / |F|` uniform additive
  share-corruption disagreement rate.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

open Probability Turing.MultiTapeTM Cslib.Crypto
open scoped ENNReal NNReal BigOperators

/-! ### Concrete Multi-Dealer DKG Joint-Key Secrecy and `t + 1` Threshold Sharpness -/

section DKGConcrete

variable {F Party Dealer : Type*} [Field F] [Fintype F] [Fintype Party]
  [DecidableEq Party] [DecidableEq Dealer]

/-- A distinguisher attacking the joint output `(jointSecret, corruptShares)` of a multi-dealer
DKG execution on its chosen party coalition `coalition`. -/
structure DKGTranscriptDistinguisher (F Party : Type*) where
  /-- The corrupted party coalition observed by the distinguisher. -/
  coalition : Finset Party
  /-- Randomized distinguishing test on `(jointSecret, coalitionShares)`. -/
  distinguish : F × (↥coalition → F) → ProbComp Bool

/-- A distinguisher attacking only the corrupted coalition's shares conditioned on a fixed target
joint secret `sk₀`. -/
structure DKGCondShareDistinguisher (F Party : Type*) where
  /-- The corrupted party coalition observed by the distinguisher. -/
  coalition : Finset Party
  /-- Randomized distinguishing test on `coalitionShares`. -/
  distinguish : (↥coalition → F) → ProbComp Bool

/-- Real multi-dealer DKG transcript game: honest dealer `h ∈ Q` samples fresh `(s_h, r_h)`
uniformly while remaining dealers in `Q` contribute fixed `(advSecrets, advCoeffs)`, and the
distinguisher sees `(∑ j ∈ Q, secrets j, (∑ j ∈ Q, share params (coeffs j) (secrets j) i)_{i ∈ T})`.
-/
noncomputable def dkgRealTranscriptGame (params : Shamir.Params F Party) (Q : Finset Dealer)
    (h : Dealer) (advSecrets : Dealer → F) (advCoeffs : Dealer → Shamir.Randomness params)
    (A : DKGTranscriptDistinguisher F Party) (_ : ℕ) : Game :=
  (PMF.uniformOfFintype (F × Shamir.Randomness params)).bind fun p =>
    let secrets := Function.update advSecrets h p.1
    let coeffs := Function.update advCoeffs h p.2
    ProbComp.eval (A.distinguish (∑ j ∈ Q, secrets j,
      fun i : ↥A.coalition => ∑ j ∈ Q, Shamir.share params (coeffs j) (secrets j) i.val))

/-- Ideal multi-dealer DKG transcript game: `(jointSecret, corruptShares)` are drawn from exact
independent uniform distributions over `F × (↥A.coalition → F)`. -/
noncomputable def dkgIdealTranscriptGame (A : DKGTranscriptDistinguisher F Party) (_ : ℕ) : Game :=
  (PMF.uniformOfFintype (F × (↥A.coalition → F))).bind fun pair =>
    ProbComp.eval (A.distinguish pair)

/-- Conditional multi-dealer DKG share game at fixed target joint secret `sk₀`, where honest
dealer `h` programs its secret share sum so total secret equals `sk₀`. -/
noncomputable def dkgCondShareGame (params : Shamir.Params F Party) (Q : Finset Dealer)
    (h : Dealer) (sk₀ : F) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Shamir.Randomness params)
    (A : DKGCondShareDistinguisher F Party) (_ : ℕ) : Game :=
  let sHonest := sk₀ - ∑ j ∈ Q.erase h, advSecrets j
  let secrets := Function.update advSecrets h sHonest
  (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
    let coeffs := Function.update advCoeffs h r
    ProbComp.eval (A.distinguish
      (fun i : ↥A.coalition => ∑ j ∈ Q, Shamir.share params (coeffs j) (secrets j) i.val))

/-- Ideal conditional share game: corrupted coalition shares are uniformly random on
`↥A.coalition → F` independently of the joint secret. -/
noncomputable def dkgIdealCondShareGame (A : DKGCondShareDistinguisher F Party) (_ : ℕ) : Game :=
  (PMF.uniformOfFintype (↥A.coalition → F)).bind fun σ => ProbComp.eval (A.distinguish σ)

/-- Exact equality between `dkgRealTranscriptGame` and `dkgIdealTranscriptGame` whenever `h ∈ Q`
and the distinguisher's coalition satisfies `A.coalition.card ≤ params.threshold`. -/
theorem eval_dkgRealTranscriptGame_eq_ideal (params : Shamir.Params F Party) (Q : Finset Dealer)
    {h : Dealer} (hh : h ∈ Q) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Shamir.Randomness params)
    (A : DKGTranscriptDistinguisher F Party) (hT : A.coalition.card ≤ params.threshold)
    (n : ℕ) :
    dkgRealTranscriptGame params Q h advSecrets advCoeffs A n =
      dkgIdealTranscriptGame A n := by
  unfold dkgRealTranscriptGame dkgIdealTranscriptGame
  rw [← dkg_jointSecret_and_corruptShares_uniform params Q hh advSecrets advCoeffs A.coalition hT,
    PMF.bind_map]
  rfl

/-- Exact equality between `dkgCondShareGame` and `dkgIdealCondShareGame` for every target joint
secret `sk₀` when `h ∈ Q` and `A.coalition.card ≤ params.threshold`. -/
theorem eval_dkgCondShareGame_eq_ideal (params : Shamir.Params F Party) (Q : Finset Dealer)
    {h : Dealer} (hh : h ∈ Q) (sk₀ : F) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Shamir.Randomness params)
    (A : DKGCondShareDistinguisher F Party) (hT : A.coalition.card ≤ params.threshold)
    (n : ℕ) :
    dkgCondShareGame params Q h sk₀ advSecrets advCoeffs A n =
      dkgIdealCondShareGame A n := by
  unfold dkgCondShareGame dkgIdealCondShareGame
  rw [← (dkg_corruptShares_uniform_given_jointSecret params Q hh sk₀ advSecrets advCoeffs
    A.coalition hT).2, PMF.bind_map]
  rfl

/-- Concrete `0`-error joint `(jointSecret, corruptShares)` DKG secrecy over arbitrary resource
predicates `Within` enforcing `A.coalition.card ≤ params.threshold`. -/
theorem indistinguishableWithin_dkgTranscript {Resource : Type*}
    {Within : ℕ → Resource → DKGTranscriptDistinguisher F Party → Prop}
    (params : Shamir.Params F Party) (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : Dealer → F) (advCoeffs : Dealer → Shamir.Randomness params)
    (hCoalition : ∀ n res A, Within n res A → A.coalition.card ≤ params.threshold) :
    Game.IndistinguishableWithin (dkgRealTranscriptGame params Q h advSecrets advCoeffs)
      dkgIdealTranscriptGame Within (fun _ _ => 0) := by
  intro n res A hA
  dsimp only
  rw [eval_dkgRealTranscriptGame_eq_ideal params Q hh advSecrets advCoeffs A
    (hCoalition n res A hA) n, Game.advantage_self]

/-- Concrete `0`-error conditional DKG share secrecy at any target joint secret `sk₀` over
arbitrary `Within` enforcing `A.coalition.card ≤ params.threshold`. -/
theorem indistinguishableWithin_dkgCondShares {Resource : Type*}
    {Within : ℕ → Resource → DKGCondShareDistinguisher F Party → Prop}
    (params : Shamir.Params F Party) (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (sk₀ : F) (advSecrets : Dealer → F) (advCoeffs : Dealer → Shamir.Randomness params)
    (hCoalition : ∀ n res A, Within n res A → A.coalition.card ≤ params.threshold) :
    Game.IndistinguishableWithin (dkgCondShareGame params Q h sk₀ advSecrets advCoeffs)
      dkgIdealCondShareGame Within (fun _ _ => 0) := by
  intro n res A hA
  dsimp only
  rw [eval_dkgCondShareGame_eq_ideal params Q hh sk₀ advSecrets advCoeffs A
    (hCoalition n res A hA) n, Game.advantage_self]

private theorem succProbability_bind_uniform {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ProbComp Bool) (s : ℝ≥0)
    (hs : ∑ a : α, (ProbComp.eval (p a) true).toNNReal = s) :
    Game.succProbability ((PMF.uniformOfFintype α).bind fun a => ProbComp.eval (p a)) =
      s / Fintype.card α := by
  rw [Game.succProbability, PMF.bind_apply, tsum_fintype,
    ENNReal.toNNReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toNNReal_mul, PMF.uniformOfFintype_apply, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]
  rw [← Finset.mul_sum, hs, inv_mul_eq_div]

variable [DecidableEq F]

/-- Deterministic reconstruction distinguisher on an authorized coalition `T`: reconstructs the
Shamir secret from `T`'s shares and checks whether it matches `jointSecret`. -/
noncomputable def dkgReconstructDistinguisher (params : Shamir.Params F Party) (T : Finset Party) :
    DKGTranscriptDistinguisher F Party where
  coalition := T
  distinguish pair := pure (decide (Shamir.reconstruct params T pair.2 = pair.1))

omit [DecidableEq Party] in
/-- On any authorized coalition `T`, `dkgReconstructDistinguisher` outputs `true` with probability
`1` in `dkgRealTranscriptGame`. -/
theorem eval_dkgRealTranscriptGame_reconstruct_eq_pure_true (params : Shamir.Params F Party)
    (Q : Finset Dealer) {h : Dealer} (_ : h ∈ Q) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Shamir.Randomness params) {T : Finset Party}
    (hT : Shamir.authorized params T) (n : ℕ) :
    dkgRealTranscriptGame params Q h advSecrets advCoeffs
        (dkgReconstructDistinguisher params T) n =
      PMF.pure true := by
  unfold dkgRealTranscriptGame dkgReconstructDistinguisher
  dsimp only
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun p _ => ?_
  rw [ProbComp.eval_pure]
  have hrec : Shamir.reconstruct params T (fun i : ↥T => ∑ j ∈ Q,
      Shamir.share params (Function.update advCoeffs h p.2 j)
        (Function.update advSecrets h p.1 j) i.val) =
      ∑ j ∈ Q, Function.update advSecrets h p.1 j := by
    have hfun : (fun i : ↥T => ∑ j ∈ Q, Shamir.share params
        (Function.update advCoeffs h p.2 j) (Function.update advSecrets h p.1 j) i.val) =
        ∑ j ∈ Q, fun i : ↥T => Shamir.share params
          (Function.update advCoeffs h p.2 j) (Function.update advSecrets h p.1 j) i.val := by
      ext i; simp only [Finset.sum_apply]
    rw [hfun, Shamir.reconstruct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Shamir.reconstruct_share_eq_secret params _ _ hT
  simp only [hrec, decide_true]

/-- In `dkgIdealTranscriptGame`, `dkgReconstructDistinguisher` accepts with exact probability
`1 / |F|` (independent random secret match). -/
theorem succProbability_dkgIdealTranscriptGame_reconstruct (params : Shamir.Params F Party)
    (T : Finset Party) (n : ℕ) :
    Game.succProbability (dkgIdealTranscriptGame (dkgReconstructDistinguisher params T) n) =
      (Fintype.card F : ℝ≥0)⁻¹ := by
  unfold dkgIdealTranscriptGame dkgReconstructDistinguisher
  dsimp only
  have hprob : ∀ p : F × (↥T → F),
      (ProbComp.eval (pure (decide (Shamir.reconstruct params T p.2 = p.1))) true).toNNReal =
        if p.1 = Shamir.reconstruct params T p.2 then (1 : ℝ≥0) else 0 := by
    intro p
    rw [ProbComp.eval_pure, PMF.pure_apply]
    by_cases h : p.1 = Shamir.reconstruct params T p.2
    · rw [decide_eq_true h.symm]
      simp only [h, ↓reduceIte, ENNReal.toNNReal_one]
    · rw [decide_eq_false (fun heq => h heq.symm)]
      simp only [h, Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]
  have hsum : ∑ p : F × (↥T → F),
      (ProbComp.eval (pure (decide (Shamir.reconstruct params T p.2 = p.1))) true).toNNReal =
      (Fintype.card (↥T → F) : ℝ≥0) := by
    simp_rw [hprob]
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [succProbability_bind_uniform _ _ hsum, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    mul_inv, mul_comm (Fintype.card F : ℝ≥0)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ↥T → F))), one_mul]

/-- Exact distinguishing advantage `1 - 1 / |F|` of `dkgReconstructDistinguisher` on any
authorized coalition `T`. -/
theorem advantage_dkgTranscript_reconstruct_eq (params : Shamir.Params F Party)
    (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q) (advSecrets : Dealer → F)
    (advCoeffs : Dealer → Shamir.Randomness params) {T : Finset Party}
    (hT : Shamir.authorized params T) (n : ℕ) :
    Game.advantage
        (dkgRealTranscriptGame params Q h advSecrets advCoeffs
          (dkgReconstructDistinguisher params T) n)
        (dkgIdealTranscriptGame (dkgReconstructDistinguisher params T) n) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ := by
  rw [eval_dkgRealTranscriptGame_reconstruct_eq_pure_true params Q hh advSecrets advCoeffs hT n,
    Game.advantage, Game.succProbability, PMF.pure_apply]
  simp only [↓reduceIte, ENNReal.toNNReal_one,
    succProbability_dkgIdealTranscriptGame_reconstruct params T n, NNReal.nndist_eq]
  have hle : (Fintype.card F : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)
  exact max_eq_left (by simp only [tsub_eq_zero_iff_le.mpr hle, zero_le])

/-- Concrete threshold sharpness: over any resource model `Within` that admits
`dkgReconstructDistinguisher params T` for an authorized coalition `T`, multi-dealer DKG
indistinguishability fails for every `ε < 1 - 1 / |F|`. -/
theorem not_indistinguishableWithin_dkgTranscript_of_authorized {Resource : Type*}
    {Within : ℕ → Resource → DKGTranscriptDistinguisher F Party → Prop}
    (params : Shamir.Params F Party) (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : Dealer → F) (advCoeffs : Dealer → Shamir.Randomness params)
    {T : Finset Party} (hT : Shamir.authorized params T) {n : ℕ} {res : Resource} {ε : ℝ≥0}
    (hε : ε < 1 - (Fintype.card F : ℝ≥0)⁻¹)
    (hWithin : Within n res (dkgReconstructDistinguisher params T)) :
    ¬ Game.IndistinguishableWithin (dkgRealTranscriptGame params Q h advSecrets advCoeffs)
        dkgIdealTranscriptGame Within (fun _ _ => ε) := by
  intro hInd
  have hBound := hInd n res (dkgReconstructDistinguisher params T) hWithin
  rw [advantage_dkgTranscript_reconstruct_eq params Q hh advSecrets advCoeffs hT n] at hBound
  exact not_le_of_gt hε hBound

end DKGConcrete

/-! ### Concrete Threshold ElGamal CPA → Single-Party ElGamal CPA and DDH -/

section ThresholdElGamalCPA

/-- Two-stage chosen-message adversary for Threshold ElGamal over `PrimeOrderGroupFamily`:
Phase 1 receives `(n, pk, corruptShareWords)` (where `corruptShareWords : List ℕ` carries the
natural-number representatives in `0 .. F.order d - 1` of the corrupted coalition's shares) and
returns two candidate messages together with a saved state; Phase 2 guesses the challenge bit. -/
structure ThresholdElGamalAdversary (Msg : Type) where
  /-- Select challenge messages `(m₀, m₁)` and saved state given `(n, pk, corruptShareWords)`. -/
  choose : ℕ → List Bool → List ℕ → ProbComp ((Msg × Msg) × List Bool)
  /-- Distinguish the challenge ciphertext from `(n, state, ct)`. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict-PPT admissibility for a `ThresholdElGamalAdversary` over message encoding
`encMsg`. -/
structure ThresholdElGamalAdversary.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (adversary : ThresholdElGamalAdversary Msg) : Prop where
  /-- Phase 1 is uniform strict PPT on `(n, pk, corruptShareWords)`. -/
  choose : IsPPTOn (encProd encUnary (encProd encBits (encList encNat)))
    (Encryption.encChoiceOut encMsg) (fun p => adversary.choose p.1 p.2.1 p.2.2)
  /-- Phase 2 is uniform strict PPT on `(n, state, ct)`. -/
  guess : IsPPTOn Encryption.encGuessInput encBool
    (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- Fix the corrupted coalition's share word schedule `shares : ℕ → List ℕ` inside a
`ThresholdElGamalAdversary` to yield an ordinary `Encryption.AdversaryOf Msg`. -/
def ThresholdElGamalAdversary.withShareWords {Msg : Type}
    (adversary : ThresholdElGamalAdversary Msg) (shares : ℕ → List ℕ) :
    Encryption.AdversaryOf Msg where
  choose n pk := adversary.choose n pk (shares n)
  guess := adversary.guess

/-- Deterministic one-share-vector specialization at parameter `n`, returning `[]` at all other
parameters (for pointwise `PMF` averaging across uniform share vectors). -/
def ThresholdElGamalAdversary.atShareVector {Msg : Type}
    (adversary : ThresholdElGamalAdversary Msg) {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {Party : ℕ → Type} (T : ∀ n, Finset (Party n))
    (n₀ : ℕ) (σ : Fin (T n₀).card → ZMod (F.order (d n₀))) :
    Encryption.AdversaryOf Msg where
  choose m pk :=
    if h : m = n₀ then
      let σ' : Fin (T m).card → ZMod (F.order (d m)) := h ▸ σ
      adversary.choose m pk (List.ofFn fun j => (σ' j).val)
    else
      adversary.choose m pk (List.replicate (T m).card 0)
  guess := adversary.guess

private theorem atShareVector_choose_self {Msg : Type}
    (adversary : ThresholdElGamalAdversary Msg) (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {Party : ℕ → Type} (T : ∀ n, Finset (Party n))
    (n : ℕ) (σ : Fin (T n).card → ZMod (F.order (d n)))
    (pk : List Bool) :
    (adversary.atShareVector T n σ).choose n pk =
      adversary.choose n pk (List.ofFn fun j => (σ j).val) := by
  dsimp only [ThresholdElGamalAdversary.atShareVector]
  simp only [↓reduceDIte]

/-- Threshold ElGamal IND-CPA game with multi-dealer Shamir DKG:
honest dealer `h n ∈ Q n` samples `(s_h, r_h)` uniformly, forms joint secret `sk` and public key
`sk • g`, reveals the corrupted coalition's shares `List.ofFn (fun j => (σ (e n j)).val)` to the
adversary, and encrypts the chosen admissible challenge message under ElGamal. -/
noncomputable def thresholdElGamalMsgCPAGame {Msg : Type} (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) {Party Dealer : Type} [Fintype Party] [DecidableEq Dealer]
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) Party)
    (Q : Finset Dealer) (h : Dealer)
    (advSecrets : ∀ n, Dealer → ZMod (F.order (d n)))
    (advCoeffs : ∀ n, Dealer → Shamir.Randomness (params n))
    (T : Finset Party) (e : Fin T.card ≃ ↥T)
    (adversary : ThresholdElGamalAdversary Msg) (bit : Bool) (n : ℕ) : Game := do
  let p ← PMF.uniformOfFintype (ZMod (F.order (d n)) × Shamir.Randomness (params n))
  let sk := ∑ j ∈ Q, Function.update (advSecrets n) h p.1 j
  let σ : ↥T → ZMod (F.order (d n)) := fun i =>
    ∑ j ∈ Q, Shamir.share (params n) (Function.update (advCoeffs n) h p.2 j)
      (Function.update (advSecrets n) h p.1 j) i.val
  let pk := encProd F.encDesc encBits (d n, F.encode (d n) (sk • F.generator (d n)))
  let choice ← ProbComp.eval (adversary.choose n pk (List.ofFn fun j => (σ (e j)).val))
  if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
    let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    let β ← PMF.uniformOfFintype (ZMod (F.order (d n)))
    let ct := encProd encBits encBits
      (F.encode (d n) (β • F.generator (d n)),
        F.add (d n, F.encode (d n) ((sk * β) • F.generator (d n)), encodeMsg (d n) m))
    ProbComp.eval (adversary.guess n choice.2 ct)
  else
    pure false

/-- Single-party ElGamal adversary simulating threshold DKG coalition shares in `ProbComp` via
`k n` independent `F.sampleExp n (d n)` draws reduced modulo `F.order (d n)`. -/
noncomputable def thresholdToElGamalAdversary {Msg : Type} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (k : ℕ → ℕ) (adversary : ThresholdElGamalAdversary Msg) :
    Encryption.AdversaryOf Msg where
  choose n pk := do
    let raw ← OracleComp.replicate (k n) (F.sampleExp n (d n))
    let shares := raw.map (· % F.order (d n))
    adversary.choose n pk shares
  guess := adversary.guess

private theorem elGamalMsgCPAGameOn_pure_setup {Msg : Type} (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (A : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) A bit n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        let pk := encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))
        (ProbComp.eval (A.choose n pk)).bind fun choice =>
          if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
            let m :=
              if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
            (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
              let ct := encProd encBits encBits
                (F.encode (d n) (β • F.generator (d n)),
                  F.add (d n, F.encode (d n) ((α * β) • F.generator (d n)), encodeMsg (d n) m))
              ProbComp.eval (A.guess n choice.2 ct)
          else
            PMF.pure false := by
  simp only [PrimeOrderGroupFamily.elGamalMsgCPAGameOn, PrimeOrderGroupFamily.elGamalMsgCPAGameWith,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]

/-- Exact `(loss = 1, err = 0)` mixture decomposition: `thresholdElGamalMsgCPAGame` equals the
uniform average over `σ : Fin T.card → ZMod (F.order (d n))` of single-party `elGamalMsgCPAGameOn`
for `adversary.atShareVector (fun _ => T) (fun _ => e) n σ`. -/
theorem eval_thresholdElGamalMsgCPAGame_eq_bind {Msg : Type} (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) {Party Dealer : Type} [Fintype Party] [DecidableEq Dealer]
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) Party)
    (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : ∀ n, Dealer → ZMod (F.order (d n)))
    (advCoeffs : ∀ n, Dealer → Shamir.Randomness (params n))
    (T : Finset Party) (hT : ∀ n, T.card ≤ (params n).threshold) (e : Fin T.card ≃ ↥T)
    (adversary : ThresholdElGamalAdversary Msg) (bit : Bool) (n : ℕ) :
    thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
        adversary bit n =
      (PMF.uniformOfFintype (Fin T.card → ZMod (F.order (d n)))).bind fun σ =>
        F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m))
          (adversary.atShareVector (fun _ => T) n σ) bit n := by
  classical
  have hunif := dkg_jointSecret_and_corruptShares_uniform (params n) Q hh (advSecrets n)
    (advCoeffs n) T (hT n)
  let cont : ZMod (F.order (d n)) × (↥T → ZMod (F.order (d n))) → Game := fun pair =>
    let pk := encProd F.encDesc encBits (d n, F.encode (d n) (pair.1 • F.generator (d n)))
    (ProbComp.eval (adversary.choose n pk (List.ofFn fun j => (pair.2 (e j)).val))).bind
      fun choice =>
        if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
          let m := if bit then Encryption.ChoiceOut.msg₁ choice
            else Encryption.ChoiceOut.msg₀ choice
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            let ct := encProd encBits encBits
              (F.encode (d n) (β • F.generator (d n)),
                F.add (d n, F.encode (d n) ((pair.1 * β) • F.generator (d n)),
                  encodeMsg (d n) m))
            ProbComp.eval (adversary.guess n choice.2 ct)
        else
          PMF.pure false
  have h1 : thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
      adversary bit n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)) × (↥T → ZMod (F.order (d n))))).bind cont := by
    rw [← hunif, PMF.bind_map]
    rfl
  rw [h1]
  let heqv : (Fin T.card → ZMod (F.order (d n))) × ZMod (F.order (d n)) ≃
      (ZMod (F.order (d n)) × (↥T → ZMod (F.order (d n)))) :=
    { toFun := fun p => (p.2, fun i => p.1 (e.symm i))
      invFun := fun p => (fun j => p.2 (e j), p.1)
      left_inv := fun ⟨σ, α⟩ => by ext <;> simp
      right_inv := fun ⟨α, τ⟩ => by ext <;> simp }
  rw [← PMF.uniformOfFintype_map_equiv heqv, PMF.bind_map, ← PMF.uniformOfFintype_prod,
    PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
  rw [PMF.bind_map, elGamalMsgCPAGameOn_pure_setup]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  dsimp only [cont, heqv]
  simp only [Function.comp_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rw [atShareVector_choose_self adversary F d (fun _ => T) n σ]
  simp only [ThresholdElGamalAdversary.atShareVector]

/-- Concrete zero-loss reduction from `thresholdElGamalMsgCPAGame` to `F.elGamalMsgCPAGameOn`:
over any `WithinEG` admitting every share-vector specialization `adversary.atShareVector ...`,
single-party ElGamal IND-CPA security with error `ε n res` transfers verbatim (`loss = 1`,
`err = 0`) to `thresholdElGamalMsgCPAGame`. -/
theorem indistinguishableWithin_thresholdElGamal_of_elGamal {Msg : Type} (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) {Party Dealer : Type} [Fintype Party] [DecidableEq Dealer]
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) Party)
    (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : ∀ n, Dealer → ZMod (F.order (d n)))
    (advCoeffs : ∀ n, Dealer → Shamir.Randomness (params n))
    (T : Finset Party) (hT : ∀ n, T.card ≤ (params n).threshold) (e : Fin T.card ≃ ↥T)
    {ResTh ResEG : Type*}
    {WithinTh : ℕ → ResTh → ThresholdElGamalAdversary Msg → Prop}
    {WithinEG : ℕ → ResEG → Encryption.AdversaryOf Msg → Prop}
    {ε_eg : ℕ → ResEG → ℝ≥0}
    (hEG : Game.IndistinguishableWithin
      (fun B n => F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B false n)
      (fun B n => F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B true n)
      WithinEG ε_eg)
    (mapRes : ℕ → ResTh → ResEG)
    (hMap : ∀ n res A, WithinTh n res A →
      ∀ σ : Fin T.card → ZMod (F.order (d n)),
        WithinEG n (mapRes n res) (A.atShareVector (fun _ => T) n σ)) :
    Game.IndistinguishableWithin
      (fun A n => thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets
        advCoeffs T e A false n)
      (fun A n => thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets
        advCoeffs T e A true n)
      WithinTh (fun n res => ε_eg n (mapRes n res)) := by
  intro n res A hA
  dsimp only
  rw [eval_thresholdElGamalMsgCPAGame_eq_bind F valid encodeMsg d params Q hh advSecrets
      advCoeffs T hT e A false n,
    eval_thresholdElGamalMsgCPAGame_eq_bind F valid encodeMsg d params Q hh advSecrets
      advCoeffs T hT e A true n]
  exact Game.advantage_bind_le_nnreal _ _ _ fun σ =>
    hEG n (mapRes n res) (A.atShareVector (fun _ => T) n σ) (hMap n res A hA σ)

private theorem eval_elGamalMsgCPAGameOn_thresholdToElGamal {Msg : Type}
    (F : PrimeOrderGroupFamily) (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (k : ℕ → ℕ)
    (adversary : ThresholdElGamalAdversary Msg) (bit : Bool) (n : ℕ) :
    F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m))
        (thresholdToElGamalAdversary F d k adversary) bit n =
      (PMF.iid (ProbComp.eval (F.sampleExp n (d n))) (k n)).bind fun raw =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
          let pk := encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))
          (ProbComp.eval (adversary.choose n pk
              (List.ofFn fun j => (raw j : ZMod (F.order (d n))).val))).bind fun choice =>
            if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice)
            then
              let m := if bit then Encryption.ChoiceOut.msg₁ choice
                else Encryption.ChoiceOut.msg₀ choice
              (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
                let ct := encProd encBits encBits
                  (F.encode (d n) (β • F.generator (d n)),
                    F.add (d n, F.encode (d n) ((α * β) • F.generator (d n)),
                      encodeMsg (d n) m))
                ProbComp.eval (adversary.guess n choice.2 ct)
            else
              PMF.pure false := by
  rw [elGamalMsgCPAGameOn_pure_setup]
  simp only [thresholdToElGamalAdversary, ProbComp.eval_bind,
    ProbComp.eval_replicate_iid, PMF.bind_map, PMF.bind_bind]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun raw _ => ?_
  simp only [List.map_ofFn, Function.comp_def, ZMod.val_natCast]

/-- Pointwise closeness bound: replacing exact DKG uniform `T`-shares by `F.sampleExp n (d n)`
inside `thresholdToElGamalAdversary` perturbs each game side (`bit = false` or `bit = true`) by at
most `T.card / 2 ^ n`. -/
theorem advantage_thresholdElGamal_sampleExp_bit_le {Msg : Type} (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) {Party Dealer : Type} [Fintype Party] [DecidableEq Dealer]
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) Party)
    (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : ∀ n, Dealer → ZMod (F.order (d n)))
    (advCoeffs : ∀ n, Dealer → Shamir.Randomness (params n))
    (T : Finset Party) (hT : ∀ n, T.card ≤ (params n).threshold) (e : Fin T.card ≃ ↥T)
    (adversary : ThresholdElGamalAdversary Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
        (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
          adversary bit n)
        (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m))
          (thresholdToElGamalAdversary F d (fun _ => T.card) adversary) bit n) ≤
      (T.card : ℝ≥0) / 2 ^ n := by
  rw [eval_thresholdElGamalMsgCPAGame_eq_bind F valid encodeMsg d params Q hh advSecrets
      advCoeffs T hT e adversary bit n,
    eval_elGamalMsgCPAGameOn_thresholdToElGamal]
  let k : (Fin T.card → ZMod (F.order (d n))) → Game := fun σ =>
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
      let pk := encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))
      (ProbComp.eval (adversary.choose n pk (List.ofFn fun j => (σ j).val))).bind fun choice =>
        if valid n pk (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
          let m := if bit then Encryption.ChoiceOut.msg₁ choice
            else Encryption.ChoiceOut.msg₀ choice
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            let ct := encProd encBits encBits
              (F.encode (d n) (β • F.generator (d n)),
                F.add (d n, F.encode (d n) ((α * β) • F.generator (d n)), encodeMsg (d n) m))
            ProbComp.eval (adversary.guess n choice.2 ct)
        else
          PMF.pure false
  have hL : (PMF.uniformOfFintype (Fin T.card → ZMod (F.order (d n)))).bind (fun σ =>
      F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m))
        (adversary.atShareVector (fun _ => T) n σ) bit n) =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order (d n)))) T.card).bind k := by
    rw [PMF.iid_uniformOfFintype]
    refine PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
    rw [elGamalMsgCPAGameOn_pure_setup]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    simp only [atShareVector_choose_self adversary F d (fun _ => T) n σ]
    rfl
  rw [hL, Game.advantage_comm]
  exact F.advantage_bind_iid_sampleExp_le n (d n) T.card k

/-- Concrete reduction from `thresholdElGamalMsgCPAGame` to `elGamalMsgCPAGameOn` for the
`sampleExp`-simulated `thresholdToElGamalAdversary`:
`thresholdAdv ≤ elGamalAdv[thresholdToElGamalAdversary] + 2 * T.card / 2 ^ n`. -/
theorem advantage_thresholdElGamalMsgCPAGame_le_elGamal {Msg : Type} (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) {Party Dealer : Type} [Fintype Party] [DecidableEq Dealer]
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) Party)
    (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : ∀ n, Dealer → ZMod (F.order (d n)))
    (advCoeffs : ∀ n, Dealer → Shamir.Randomness (params n))
    (T : Finset Party) (hT : ∀ n, T.card ≤ (params n).threshold) (e : Fin T.card ≃ ↥T)
    (adversary : ThresholdElGamalAdversary Msg) (n : ℕ) :
    Game.advantage
        (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
          adversary false n)
        (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
          adversary true n) ≤
      Game.advantage
          (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m))
            (thresholdToElGamalAdversary F d (fun _ => T.card) adversary) false n)
          (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m))
            (thresholdToElGamalAdversary F d (fun _ => T.card) adversary) true n) +
        2 * (T.card : ℝ≥0) / 2 ^ n := by
  let B := thresholdToElGamalAdversary F d (fun _ => T.card) adversary
  have h0 := advantage_thresholdElGamal_sampleExp_bit_le F valid encodeMsg d params Q hh advSecrets
    advCoeffs T hT e adversary false n
  have h1 := advantage_thresholdElGamal_sampleExp_bit_le F valid encodeMsg d params Q hh advSecrets
    advCoeffs T hT e adversary true n
  have htri :
      Game.advantage
          (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
            adversary false n)
          (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
            adversary true n) ≤
        Game.advantage
            (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
              adversary false n)
            (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B false n) +
          (Game.advantage
              (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B false n)
              (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B true n) +
            Game.advantage
              (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B true n)
              (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
                adversary true n)) :=
    (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl (Game.advantage_triangle _ _ _))
  rw [Game.advantage_comm
      (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B true n) _] at htri
  have hcomb : (T.card : ℝ≥0) / 2 ^ n + (T.card : ℝ≥0) / 2 ^ n = 2 * (T.card : ℝ≥0) / 2 ^ n := by
    ring
  calc _ ≤ (T.card : ℝ≥0) / 2 ^ n +
        (Game.advantage
            (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B false n)
            (F.elGamalMsgCPAGameOn valid encodeMsg (fun m => PMF.pure (d m)) B true n) +
          (T.card : ℝ≥0) / 2 ^ n) := htri.trans (add_le_add h0 (add_le_add le_rfl h1))
    _ = _ := by rw [← hcomb]; ring

/-- Full concrete Threshold ElGamal CPA → DDH bound combining DKG share simulation with
`F.advantage_elGamalMsgCPAGameOn_le_ideal`:
`thresholdAdv ≤ ddhAdv(false) + ddhAdv(true) + 2 * T.card / 2 ^ n`. -/
theorem advantage_thresholdElGamalMsgCPAGame_le_ddh_add {Msg : Type} (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) {Party Dealer : Type} [Fintype Party] [DecidableEq Dealer]
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) Party)
    (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : ∀ n, Dealer → ZMod (F.order (d n)))
    (advCoeffs : ∀ n, Dealer → Shamir.Randomness (params n))
    (T : Finset Party) (hT : ∀ n, T.card ≤ (params n).threshold) (e : Fin T.card ≃ ↥T)
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (adversary : ThresholdElGamalAdversary Msg) (n : ℕ) :
    let B := thresholdToElGamalAdversary F d (fun _ => T.card) adversary
    let setup := fun m => PMF.pure (d m)
    Game.advantage
        (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
          adversary false n)
        (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
          adversary true n) ≤
      Game.advantage
          (F.ddhRealGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg B false) n)
          (F.ddhRandomGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg B false) n) +
        Game.advantage
          (F.ddhRealGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg B true) n)
          (F.ddhRandomGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg B true) n) +
        2 * (T.card : ℝ≥0) / 2 ^ n := by
  intro B setup
  refine (advantage_thresholdElGamalMsgCPAGame_le_elGamal F valid encodeMsg d params Q hh advSecrets
    advCoeffs T hT e adversary n).trans ?_
  exact add_le_add (F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg setup B n hsound)
    le_rfl

/-- `thresholdToElGamalAdversary F d k adversary` is uniform strict PPT (`AdversaryOf.IsPPT`)
whenever `d`, `k`, and `adversary` are polynomial-time. -/
theorem isPPT_thresholdToElGamalAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc} {k : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hk : ComputableInPolyTime k encUnary encUnary)
    {adversary : ThresholdElGamalAdversary Msg} (hA : adversary.IsPPT encMsg) :
    (thresholdToElGamalAdversary F d k adversary).IsPPT encMsg := by
  refine ⟨?_, hA.guess⟩
  have hrep : IsPPTOn (encProd encUnary encBits) (encList encNat)
      (fun p : ℕ × List Bool => OracleComp.replicate (k p.1) (F.sampleExp p.1 (d p.1))) :=
    (F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary encBits)
      (hd.comp (ComputableInPolyTime.fst encUnary encBits))).replicate
      (hk.comp (ComputableInPolyTime.fst encUnary encBits))
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List ℕ =>
        p.2.map (· % F.order (d p.1.1)))
      (encProd (encProd encUnary encBits) (encList encNat)) (encList encNat) := by
    have hmod : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List ℕ) × ℕ => q.2 % F.order (d q.1.1.1))
        (encProd (encProd (encProd encUnary encBits) (encList encNat)) encNat) encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ encNat)
        (F.computableInPolyTime_order.comp (hd.comp
          (ComputableInPolyTime.fst _ encBits |>.comp
            (ComputableInPolyTime.fst _ (encList encNat) |>.comp
              (ComputableInPolyTime.fst _ encNat)))))
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ (encList encNat)) hmod
  have hstep1 : IsPPTOn (encProd encUnary encBits) (encList encNat)
      (fun p : ℕ × List Bool =>
        (List.map (· % F.order (d p.1))) <$>
          OracleComp.replicate (k p.1) (F.sampleExp p.1 (d p.1))) :=
    Probability.IsPPTOn.map_with hrep hmap
  have hchoosePre : IsPPTOn (encProd (encProd encUnary encBits) (encList encNat))
      (Encryption.encChoiceOut encMsg)
      (fun pair : (ℕ × List Bool) × List ℕ => adversary.choose pair.1.1 pair.1.2 pair.2) :=
    Probability.IsPPTOn.preprocess hA.choose
      (prepare := fun q : (ℕ × List Bool) × List ℕ => (q.1.1, q.1.2, q.2))
      (ComputableInPolyTime.prod
        ((ComputableInPolyTime.fst encUnary encBits).comp
          (ComputableInPolyTime.fst (encProd encUnary encBits) (encList encNat)))
        (ComputableInPolyTime.prod
          ((ComputableInPolyTime.snd encUnary encBits).comp
            (ComputableInPolyTime.fst (encProd encUnary encBits) (encList encNat)))
          (ComputableInPolyTime.snd (encProd encUnary encBits) (encList encNat))))
  have hchoose := Probability.IsPPTOn.bind_with hstep1
    (second := fun x rs => adversary.choose x.1 x.2 rs) hchoosePre
  refine hchoose.congr fun p => ?_
  simp only [thresholdToElGamalAdversary, ProbComp.eval_bind]
  rw [ProbComp.eval_map, PMF.bind_map]
  rfl

/-- **DDH implies multi-dealer Threshold ElGamal IND-CPA** (`ThresholdElGamalAdversary.IsPPT`):
when `d` is polynomial-time and DDH holds on `fun m => PMF.pure (d m)`, every uniform strict-PPT
adversary against a threshold-bounded coalition `T` (`T.card ≤ (params n).threshold`) has
negligible advantage in `thresholdElGamalMsgCPAGame`. -/
theorem DDH.thresholdElGamalCPA {Msg : Type} {encMsg : Msg ↪ List Bool}
    {F : PrimeOrderGroupFamily} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun m => PMF.pure (d m)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElements encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {Party Dealer : Type} [Fintype Party] [DecidableEq Dealer]
    (params : ∀ n, Shamir.Params (ZMod (F.order (d n))) Party)
    (Q : Finset Dealer) {h : Dealer} (hh : h ∈ Q)
    (advSecrets : ∀ n, Dealer → ZMod (F.order (d n)))
    (advCoeffs : ∀ n, Dealer → Shamir.Randomness (params n))
    (T : Finset Party) (hT : ∀ n, T.card ≤ (params n).threshold) (e : Fin T.card ≃ ↥T)
    {adversary : ThresholdElGamalAdversary Msg} (hA : adversary.IsPPT encMsg) :
    Negligible fun n =>
      Game.advantage
        (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
          adversary false n)
        (thresholdElGamalMsgCPAGame F valid encodeMsg d params Q h advSecrets advCoeffs T e
          adversary true n) := by
  let B := thresholdToElGamalAdversary F d (fun _ => T.card) adversary
  have hBPPT : B.IsPPT encMsg :=
    isPPT_thresholdToElGamalAdversary hd (ComputableInPolyTime.const T.card) hA
  have hddh₀ := hDDH _ (F.isPPT_elGamalMsgToDDHDistinguisher hvalid hencMsg hBPPT false)
  have hddh₁ := hDDH _ (F.isPPT_elGamalMsgToDDHDistinguisher hvalid hencMsg hBPPT true)
  have hstat : Negligible (fun n => (2 * (T.card : ℝ≥0)) / 2 ^ n) := by
    have hpow : Negligible (fun n => (1 : ℝ≥0) / 2 ^ n) := negligible_one_div_two_pow
    simpa [div_eq_mul_inv] using hpow.const_mul (2 * T.card)
  negligible using fun n =>
    advantage_thresholdElGamalMsgCPAGame_le_ddh_add F valid encodeMsg d params Q hh advSecrets
      advCoeffs T hT e hsound adversary n

end ThresholdElGamalCPA

/-! ### Concrete Threshold Decryption Correctness and Corrupt-Share Fault Bounds -/

section ThresholdDecryptionConcrete

variable {F Party Dealer M : Type*} [Field F] [Fintype Party] [DecidableEq Party]
  [DecidableEq Dealer] [AddCommGroup M] [Module F M] [DecidableEq M]

/-- Distinguisher testing whether threshold decryption over coalition `s` recovers target message
`target` from honest multi-dealer partial decryptions. -/
noncomputable def thresholdDecryptCorrectDistinguisher (params : Shamir.Params F Party)
    (s : Finset Party) (target : M) : (M × M) × (Party → M) → ProbComp Bool :=
  fun input => pure (decide (thresholdDecrypt params s input.2 input.1 = target))

/-- Experiment computing `(ct, fun i => partialDecrypt (skShares i) ct)` under multi-dealer DKG
shares encrypting `m` with randomness `β` and running `D`. -/
noncomputable def thresholdDecryptGame (params : Shamir.Params F Party) (Q : Finset Dealer)
    (secrets : Dealer → F) (coeffs : Dealer → Shamir.Randomness params) (g m : M) (β : F)
    (D : (M × M) × (Party → M) → ProbComp Bool) : Game :=
  let pk := (∑ j ∈ Q, secrets j) • g
  let skShares := fun i => ∑ j ∈ Q, Shamir.share params (coeffs j) (secrets j) i
  let ct := (β • g, β • pk + m)
  ProbComp.eval (D (ct, fun i => partialDecrypt (skShares i) ct))

omit [DecidableEq Party] [DecidableEq Dealer] in
/-- On any authorized coalition `s`, `thresholdDecryptCorrectDistinguisher params s m₁` accepts
encryptions of `m₁` with probability `1` and encryptions of any `m₀ ≠ m₁` with probability `0`,
refuting `Game.IndistinguishableWithin` for any `ε < 1` over arbitrary `{Within}` admitting it. -/
theorem not_indistinguishableWithin_thresholdDecrypt_of_authorized {Resource : Type*}
    {Within : ℕ → Resource → ((M × M) × (Party → M) → ProbComp Bool) → Prop}
    (params : Shamir.Params F Party) (Q : Finset Dealer) (secrets : Dealer → F)
    (coeffs : Dealer → Shamir.Randomness params) (g m₀ m₁ : M) (hne : m₀ ≠ m₁) (β : F)
    {s : Finset Party} (hs : Shamir.authorized params s) {n : ℕ} {res : Resource} {ε : ℝ≥0}
    (hε : ε < 1)
    (hWithin : Within n res (thresholdDecryptCorrectDistinguisher params s m₁)) :
    ¬ Game.IndistinguishableWithin
        (fun D _ => thresholdDecryptGame params Q secrets coeffs g m₀ β D)
        (fun D _ => thresholdDecryptGame params Q secrets coeffs g m₁ β D)
        Within (fun _ _ => ε) := by
  intro hInd
  have hBound := hInd n res (thresholdDecryptCorrectDistinguisher params s m₁) hWithin
  dsimp only [thresholdDecryptGame, thresholdDecryptCorrectDistinguisher] at hBound
  rw [thresholdDecrypt_sum_shares params Q secrets coeffs g m₀ β hs,
    thresholdDecrypt_sum_shares params Q secrets coeffs g m₁ β hs,
    ProbComp.eval_pure, ProbComp.eval_pure] at hBound
  simp only [hne, decide_false, decide_true, Game.advantage_comm _ (PMF.pure true),
    Game.advantage_pure_false, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one] at hBound
  exact not_le_of_gt hε hBound

/-- Disagreement game when party `i₀ : ↥s` replaces its partial decryption with the malformed
reply `honest i₀ + δ • ct.1`: outputs `true` iff threshold decryption fails to recover `m`. -/
noncomputable def thresholdDecryptCorruptTest (params : Shamir.Params F Party) (s : Finset Party)
    (m : M) : (M × M) × (Party → M) → ProbComp Bool :=
  fun input => pure (decide (thresholdDecrypt params s input.2 input.1 ≠ m))

/-- Deterministic share-corruption refutation: for any nonzero fault `δ ≠ 0` (`β ≠ 0`, `g ≠ 0`),
authorized `s`, and corrupted member `i₀ : ↥s`, `thresholdDecryptCorruptTest` detects decryption
failure with probability `1`, refuting `Game.SuccWithin` for every `ε < 1`. -/
theorem not_succWithin_thresholdDecrypt_corrupt_of_ne_zero {Resource : Type*}
    {Within : ℕ → Resource → ((M × M) × (Party → M) → ProbComp Bool) → Prop}
    (params : Shamir.Params F Party) (r : Shamir.Randomness params) (sk : F)
    (g m : M) (β δ : F) (hδ : δ ≠ 0) (hβ : β ≠ 0) (hg : g ≠ 0) {s : Finset Party}
    (hs : Shamir.authorized params s) (i₀ : ↥s) {n : ℕ} {res : Resource} {ε : ℝ≥0}
    (hε : ε < 1)
    (hWithin : Within n res (thresholdDecryptCorruptTest params s m)) :
    ¬ Game.SuccWithin
        (fun D _ =>
          let ct := (β • g, β • sk • g + m)
          let honest := fun i => partialDecrypt (Shamir.share params r sk i) ct
          ProbComp.eval (D (ct, Function.update honest (↑i₀) (honest ↑i₀ + δ • ct.1))))
        Within (fun _ _ => ε) := by
  intro hSucc
  have hBound := hSucc n res (thresholdDecryptCorruptTest params s m) hWithin
  dsimp only [thresholdDecryptCorruptTest] at hBound
  have hne := thresholdDecrypt_corruptShare_ne params r sk g m β δ hδ hβ hg hs i₀
  dsimp only at hne hBound
  simp only [decide_eq_true hne, ProbComp.eval_pure, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one] at hBound
  exact not_le_of_gt hε hBound

/-- Randomized additive share-fault game: party `i₀ : ↥s` adds a uniformly random field offset
`δ ← PMF.uniformOfFintype F` times `ct.1` to its partial decryption; outputs `true` iff
threshold decryption disagrees with `m`. -/
noncomputable def thresholdDecryptRandomFaultGame [Fintype F] (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (sk : F) (g m : M) (β : F) (s : Finset Party)
    (i₀ : ↥s) : Game :=
  (PMF.uniformOfFintype F).bind fun δ =>
    let ct := (β • g, β • sk • g + m)
    let honest := fun i => partialDecrypt (Shamir.share params r sk i) ct
    ProbComp.eval (thresholdDecryptCorruptTest params s m
      (ct, Function.update honest (↑i₀) (honest ↑i₀ + δ • ct.1)))

/-- Under a uniformly random additive fault `δ ← PMF.uniformOfFintype F` (`β ≠ 0`, `g ≠ 0`),
threshold decryption disagrees with `m` with exact probability `1 - 1 / |F|` (`δ ≠ 0`). -/
theorem succProbability_thresholdDecryptRandomFaultGame_eq [Fintype F]
    (params : Shamir.Params F Party) (r : Shamir.Randomness params) (sk : F)
    (g m : M) (β : F) (hβ : β ≠ 0) (hg : g ≠ 0) {s : Finset Party}
    (hs : Shamir.authorized params s) (i₀ : ↥s) :
    Game.succProbability (thresholdDecryptRandomFaultGame params r sk g m β s i₀) =
      1 - (Fintype.card F : ℝ≥0)⁻¹ := by
  classical
  unfold thresholdDecryptRandomFaultGame thresholdDecryptCorruptTest
  dsimp only
  have hprob : ∀ δ : F,
      (ProbComp.eval (pure (decide (thresholdDecrypt params s
          (Function.update
            (fun i => partialDecrypt (Shamir.share params r sk i) (β • g, β • sk • g + m))
            (↑i₀)
            (partialDecrypt (Shamir.share params r sk ↑i₀) (β • g, β • sk • g + m) + δ • (β • g)))
        (β • g, β • sk • g + m) ≠ m))) true).toNNReal =
        if δ = 0 then (0 : ℝ≥0) else 1 := by
    intro δ
    by_cases hδ : δ = 0
    · have hcor := thresholdDecrypt_corruptShare params r sk g m β 0 hs i₀
      dsimp only at hcor
      simp only [mul_zero, zero_smul, add_zero, sub_zero] at hcor
      rw [hδ]
      simp only [zero_smul, add_zero, hcor, ne_eq, not_true_eq_false, decide_false,
        ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toNNReal_zero]
    · have hne := thresholdDecrypt_corruptShare_ne params r sk g m β δ hδ hβ hg hs i₀
      dsimp only at hne
      simp only [decide_eq_true hne, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte,
        ENNReal.toNNReal_one, hδ]
  have hsum : ∑ δ : F,
      (ProbComp.eval (pure (decide (thresholdDecrypt params s
          (Function.update
            (fun i => partialDecrypt (Shamir.share params r sk i) (β • g, β • sk • g + m))
            (↑i₀)
            (partialDecrypt (Shamir.share params r sk ↑i₀) (β • g, β • sk • g + m) + δ • (β • g)))
        (β • g, β • sk • g + m) ≠ m))) true).toNNReal =
      (Fintype.card F : ℝ≥0) - 1 := by
    rw [Finset.sum_congr rfl (fun δ _ => hprob δ)]
    refine eq_tsub_of_add_eq ?_
    have hz : ∑ δ : F, (if δ = 0 then (1 : ℝ≥0) else 0) = 1 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    conv_lhs => arg 2; rw [← hz]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ δ : F, (if δ = 0 then (0 : ℝ≥0) else 1) + (if δ = 0 then (1 : ℝ≥0) else 0) = 1 :=
      fun δ => by by_cases hδ : δ = 0 <;> simp [hδ]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [succProbability_bind_uniform _ _ hsum]
  have hc0 : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_mul_inv, tsub_mul, mul_inv_cancel₀ hc0, one_mul]

end ThresholdDecryptionConcrete

end Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal
