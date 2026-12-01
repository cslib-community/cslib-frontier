/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation

/-!
# Boldyreva Threshold BLS Signatures and the Rogue-Key Attack

Algebraic formalization of Boneh–Lynn–Shacham (BLS) signatures (Boneh–Lynn–Shacham, J. Cryptology
2004), Boldyreva's threshold BLS signature scheme (Boldyreva, PKC 2003; [BonehShoup2023],
Section 22.5.2), and the rogue-key attack against naive additive BLS multi-signatures over
`Cslib.Crypto.PairingGroupFamily`:

1. **Standard BLS (`blsPubKey`, `blsSign`, `blsVerify`):** over a `PairingGroupFamily` `P` at group
   parameters `desc : P.G₀.Desc`, public keys lie in `G₁` (`sk • g₁`), message hashes and
   signatures lie in `G₀` (`sk • hm`), and verification checks `e(σ, g₁) = e(hm, pk)`. Proves
   completeness (`blsVerify_blsSign`), signature uniqueness (`blsVerify_unique_sig`), and
   sensitivity to nonzero additive perturbations (`blsVerify_tamper_sig_false`).
2. **Threshold BLS (`ThresholdBLSKeys`, `dealBLSKeys`, `blsVerifyPartial`, `blsAggregateSig`):**
   using `Cslib.Crypto.Protocols.SecretSharing.Shamir` (`Params`, `share`, `authorized`,
   `Polynomial.lagrangeWeightAtZero`), proves:
   - Partial verification completeness (`blsVerifyPartial_honest`) and tampering rejection
     (`blsVerifyPartial_tamper_false`).
   - Exact aggregation completeness (`blsAggregateSig_eq_blsSign` and
     `blsVerify_blsAggregateSig`), holding for *any* partial signatures accepted by
     `blsVerifyPartial` on any authorized quorum `S` (`params.threshold < S.card`).
   - **Quorum independence (`blsAggregateSig_quorum_independent`):** any two authorized quorums
     produce the exact same aggregate signature `blsSign sk hm`.
   - **Tampering shift (`blsAggregateSig_tampered_ne`):** corrupting one share `i₀ ∈ S` by `δ ≠ 0`
     produces a distinct aggregate signature because `lagrangeWeightAtZero ≠ 0`.
   - **Threshold secrecy & share simulation (`dealBLSKeys_threshold_secrecy`,
     `dealBLSKeys_vk_uniform`, `blsPartialSig_of_agg_and_shares`):** any `≤ t` shares are
     uniformly distributed independent of `sk`, and every partial signature is a fixed Lagrange
     combination of `blsSign sk hm` and any `t` shares.
3. **Rogue-Key Attack (`naiveMultisigVerify`, `rogueKeyPK`, `rogueKeySig`, `rogueKeyForge`):**
   without proofs-of-possession, an adversary observing honest public key `pkHonest` (without
   knowing its secret key) registers `skAdv • g₁ - pkHonest` and forges valid naive aggregate
   signatures on any message hash `hm`.

## Scope

This module formalizes the exact pairing equations, Shamir threshold Lagrange aggregation,
information-theoretic key-share secrecy, algebraic partial-signature simulatability, and rogue-key
forgery over `PairingGroupFamily`. Computational Co-CDH / Gap-DH unforgeability reductions in the
random-oracle model (Boldyreva, PKC 2003; Boneh–Lynn–Shacham, J. Cryptology 2004) are outside this
module's scope.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 22.5.2 (pp. 977–978).
* A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003.
* D. Boneh, B. Lynn, H. Shacham, *Short Signatures from the Weil Pairing*, J. Cryptology 17(4),
  2004.
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdBLS

open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open scoped BigOperators

section StandardBLS

variable {P : PairingGroupFamily} {desc : P.G₀.Desc}

/-- BLS public key `sk • g₁` in `G₁`. -/
@[expose] def blsPubKey (sk : ZMod (P.G₀.order desc)) : P.G₁.Carrier desc :=
  sk • P.G₁.generator desc

/-- Deterministic BLS signature `sk • hm` in `G₀` on hashed message `hm : P.G₀.Carrier desc`. -/
@[expose] def blsSign (sk : ZMod (P.G₀.order desc)) (hm : P.G₀.Carrier desc) :
    P.G₀.Carrier desc :=
  sk • hm

/-- BLS pairing verification `e(σ, g₁) = e(hm, pk)`. -/
@[expose] def blsVerify (pk : P.G₁.Carrier desc) (hm σ : P.G₀.Carrier desc) : Bool :=
  decide (P.pair desc σ (P.G₁.generator desc) = P.pair desc hm pk)

theorem blsVerify_eq_true_iff (pk : P.G₁.Carrier desc) (hm σ : P.G₀.Carrier desc) :
    blsVerify pk hm σ = true ↔
      P.pair desc σ (P.G₁.generator desc) = P.pair desc hm pk := by
  simp [blsVerify]

theorem blsVerify_blsSign (sk : ZMod (P.G₀.order desc)) (hm : P.G₀.Carrier desc) :
    blsVerify (blsPubKey (P := P) (desc := desc) sk) hm (blsSign sk hm) = true := by
  rw [blsVerify_eq_true_iff]
  simp only [blsSign, blsPubKey, map_smul, LinearMap.smul_apply]

private theorem pair_left_eq_pair_left_imp_eq {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {σ₁ σ₂ : P.G₀.Carrier desc}
    (h : P.pair desc σ₁ (P.G₁.generator desc) = P.pair desc σ₂ (P.G₁.generator desc)) :
    σ₁ = σ₂ := by
  obtain ⟨α, hα⟩ := P.G₀.smul_generator_surjective desc (σ₁ - σ₂)
  dsimp only at hα
  have hdiff : P.pair desc (σ₁ - σ₂) (P.G₁.generator desc) = 0 := by
    have hflip := ((P.pair desc).flip (P.G₁.generator desc)).map_sub σ₁ σ₂
    simp only [LinearMap.flip_apply] at hflip
    rw [hflip, h, sub_self]
  rw [← hα] at hdiff
  have hgt : α • P.GT.generator desc = 0 := by
    have h1 : P.pair desc (α • P.G₀.generator desc) (P.G₁.generator desc) =
        α • P.GT.generator desc := by
      conv_lhs => rhs; rw [← one_smul (ZMod (P.G₀.order desc)) (P.G₁.generator desc)]
      rw [P.pair_smul_generator_smul_generator, mul_one]
    rw [← h1]
    exact hdiff
  have hα0 : α = 0 := P.GT.toFamily.smul_generator_injective desc (by simpa using hgt)
  rw [hα0, zero_smul] at hα
  exact sub_eq_zero.mp hα.symm

/-- Deterministic BLS signature uniqueness: for any fixed public key `pk` and hashed message `hm`,
at most one element `σ : P.G₀.Carrier desc` passes `blsVerify pk hm σ`. -/
theorem blsVerify_unique_sig (pk : P.G₁.Carrier desc) (hm σ₁ σ₂ : P.G₀.Carrier desc)
    (h₁ : blsVerify pk hm σ₁ = true) (h₂ : blsVerify pk hm σ₂ = true) :
    σ₁ = σ₂ := by
  rw [blsVerify_eq_true_iff] at h₁ h₂
  exact pair_left_eq_pair_left_imp_eq (h₁.trans h₂.symm)

theorem blsVerify_tamper_sig_false (sk : ZMod (P.G₀.order desc)) (hm : P.G₀.Carrier desc)
    {δ : P.G₀.Carrier desc} (hδ : δ ≠ 0) :
    blsVerify (blsPubKey (P := P) (desc := desc) sk) hm (blsSign sk hm + δ) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have heq := blsVerify_unique_sig (blsPubKey sk) hm (blsSign sk hm + δ) (blsSign sk hm) h
    (blsVerify_blsSign sk hm)
  exact hδ (add_eq_left.mp heq)

end StandardBLS

section Threshold

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {Party : Type*} [Fintype Party]

/-- Public verification keys for Boldyreva threshold BLS: joint public key `pk` and per-party
verification key shares `vk i`. -/
structure ThresholdBLSKeys (P : PairingGroupFamily) (desc : P.G₀.Desc) (Party : Type*) where
  /-- Joint threshold public key `sk • g₁`. -/
  pk : P.G₁.Carrier desc
  /-- Per-party verification key shares `sk_i • g₁`. -/
  vk : Party → P.G₁.Carrier desc

/-- Deal threshold BLS public keys from Shamir sharing `params`, polynomial coefficients `coeffs`,
and secret signing key `sk`. -/
@[expose] noncomputable def dealBLSKeys (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc)) :
    ThresholdBLSKeys P desc Party where
  pk := blsPubKey sk
  vk i := blsPubKey (Shamir.share params coeffs sk i)

/-- Verify a partial BLS signature `σ_i` from party `i` against `keys.vk i`. -/
@[expose] def blsVerifyPartial (keys : ThresholdBLSKeys P desc Party) (i : Party)
    (hm σ_i : P.G₀.Carrier desc) : Bool :=
  blsVerify (keys.vk i) hm σ_i

/-- Lagrange-weighted aggregation of partial BLS signatures over subset `S : Finset Party`:
`∑ i : S, λ_{S, i} • σ i`. -/
@[expose] noncomputable def blsAggregateSig (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (S : Finset Party) (σ : Party → P.G₀.Carrier desc) : P.G₀.Carrier desc :=
  ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i • σ i

theorem blsVerifyPartial_honest (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc))
    (i : Party) (hm : P.G₀.Carrier desc) :
    blsVerifyPartial (dealBLSKeys params coeffs sk) i hm
      (blsSign (Shamir.share params coeffs sk i) hm) = true :=
  blsVerify_blsSign (Shamir.share params coeffs sk i) hm

theorem blsVerifyPartial_tamper_false (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc))
    (i : Party) (hm : P.G₀.Carrier desc) {δ : P.G₀.Carrier desc} (hδ : δ ≠ 0) :
    blsVerifyPartial (dealBLSKeys params coeffs sk) i hm
      (blsSign (Shamir.share params coeffs sk i) hm + δ) = false :=
  blsVerify_tamper_sig_false (Shamir.share params coeffs sk i) hm hδ

/-- Exact threshold aggregation correctness: for any authorized quorum `S` (`params.threshold <
S.card`) and any partial signatures `σ` accepted by `blsVerifyPartial`, `blsAggregateSig` equals
the exact standard BLS signature `blsSign sk hm`. -/
theorem blsAggregateSig_eq_blsSign (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc))
    {S : Finset Party} (hS : Shamir.authorized params S) (hm : P.G₀.Carrier desc)
    (σ : Party → P.G₀.Carrier desc)
    (hσ : ∀ i ∈ S, blsVerifyPartial (dealBLSKeys params coeffs sk) i hm (σ i) = true) :
    blsAggregateSig params S σ = blsSign (P := P) (desc := desc) sk hm := by
  have heq : ∀ i : S, σ i = Shamir.share params coeffs sk i • hm := by
    intro i
    exact blsVerify_unique_sig ((dealBLSKeys params coeffs sk).vk i) hm (σ i)
      (blsSign (Shamir.share params coeffs sk i) hm) (hσ i i.property)
      (blsVerifyPartial_honest params coeffs sk i hm)
  simp only [blsAggregateSig]
  calc (∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i • σ i)
      = ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i •
          (Shamir.share params coeffs sk i • hm) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heq i]
    _ = sk • hm := Shamir.sum_lagrangeWeightAtZero_smul_share_smul params coeffs sk hS hm

theorem blsVerify_blsAggregateSig (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc))
    {S : Finset Party} (hS : Shamir.authorized params S) (hm : P.G₀.Carrier desc)
    (σ : Party → P.G₀.Carrier desc)
    (hσ : ∀ i ∈ S, blsVerifyPartial (dealBLSKeys params coeffs sk) i hm (σ i) = true) :
    blsVerify (dealBLSKeys params coeffs sk).pk hm (blsAggregateSig params S σ) = true := by
  rw [blsAggregateSig_eq_blsSign params coeffs sk hS hm σ hσ]
  exact blsVerify_blsSign sk hm

/-- Quorum independence / aggregate uniqueness: any two authorized quorums `S₁` and `S₂` with
valid partial signatures yield the exact same aggregate BLS signature. -/
theorem blsAggregateSig_quorum_independent
    (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc))
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁)
    (hS₂ : Shamir.authorized params S₂) (hm : P.G₀.Carrier desc)
    (σ₁ σ₂ : Party → P.G₀.Carrier desc)
    (hσ₁ : ∀ i ∈ S₁, blsVerifyPartial (dealBLSKeys params coeffs sk) i hm (σ₁ i) = true)
    (hσ₂ : ∀ i ∈ S₂, blsVerifyPartial (dealBLSKeys params coeffs sk) i hm (σ₂ i) = true) :
    blsAggregateSig params S₁ σ₁ = blsAggregateSig params S₂ σ₂ := by
  rw [blsAggregateSig_eq_blsSign params coeffs sk hS₁ hm σ₁ hσ₁,
    blsAggregateSig_eq_blsSign params coeffs sk hS₂ hm σ₂ hσ₂]

/-- Joint public-key reconstruction in `G₁` from any authorized quorum `S`. -/
theorem dealBLSKeys_pk_eq_aggregate_vk
    (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc))
    {S : Finset Party} (hS : Shamir.authorized params S) :
    (dealBLSKeys (P := P) (desc := desc) params coeffs sk).pk =
      ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i •
        (dealBLSKeys params coeffs sk).vk i :=
  (Shamir.sum_lagrangeWeightAtZero_smul_share_smul params coeffs sk hS
    (P.G₁.generator desc)).symm

/-- Corrupting a single partial signature at `i₀ ∈ S` by `δ ≠ 0` alters `blsAggregateSig` (since
its Lagrange coefficient at zero is nonzero). -/
theorem blsAggregateSig_tampered_ne [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (S : Finset Party) (σ : Party → P.G₀.Carrier desc)
    {i₀ : Party} (hi₀ : i₀ ∈ S) {δ : P.G₀.Carrier desc} (hδ : δ ≠ 0) :
    blsAggregateSig params S (Function.update σ i₀ (σ i₀ + δ)) ≠
      blsAggregateSig params S σ := by
  classical
  have hinj : Function.Injective (fun j : S => params.point j) := fun a b hab =>
    Subtype.ext (params.point_injective hab)
  have hnz : ∀ j : S, params.point j ≠ 0 := fun j => params.point_nonzero j
  have hlam : Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) ⟨i₀, hi₀⟩ ≠ 0 :=
    Shamir.Polynomial.lagrangeWeightAtZero_ne_zero hinj hnz ⟨i₀, hi₀⟩
  have hdiff :
      blsAggregateSig params S (Function.update σ i₀ (σ i₀ + δ)) =
        blsAggregateSig params S σ +
          Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) ⟨i₀, hi₀⟩ • δ := by
    simp only [blsAggregateSig]
    have hsplit :
        (∑ j : S, Shamir.Polynomial.lagrangeWeightAtZero (fun k : S => params.point k) j •
            Function.update σ i₀ (σ i₀ + δ) j) =
          (∑ j : S, (Shamir.Polynomial.lagrangeWeightAtZero (fun k : S => params.point k) j •
              σ j +
            if j = ⟨i₀, hi₀⟩ then
              Shamir.Polynomial.lagrangeWeightAtZero (fun k : S => params.point k) j • δ
            else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (j : Party) = i₀
      · have hj' : j = ⟨i₀, hi₀⟩ := Subtype.ext hj
        subst hj'
        simp [Function.update_self, smul_add]
      · have hj' : j ≠ ⟨i₀, hi₀⟩ := fun h => hj (congrArg Subtype.val h)
        simp [Function.update_of_ne hj, hj']
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hdiff]
  intro heq
  have hsmul :
      Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) ⟨i₀, hi₀⟩ • δ = 0 :=
    add_eq_left.mp heq
  exact hδ (smul_eq_zero.mp hsmul |>.resolve_left hlam)

/-- Information-theoretic `t`-threshold secrecy of secret key shares: for any coalition `I` with
`I.card ≤ params.threshold`, the restricted secret-key shares under uniform polynomial randomness
are uniformly distributed on `I → ZMod q`, independent of `sk`. -/
theorem dealBLSKeys_threshold_secrecy [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order desc)) Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) (sk : ZMod (P.G₀.order desc)) :
    (PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun coeffs (i : I) => Shamir.share params coeffs sk i) =
      PMF.uniformOfFintype (I → ZMod (P.G₀.order desc)) :=
  Shamir.uniformOfFintype_map_restrict_share params I hI sk

/-- Information-theoretic `t`-threshold privacy of verification key shares: for any coalition `I`
with `I.card ≤ params.threshold`, the restricted tuple `i ↦ (dealBLSKeys params coeffs sk).vk i`
has the exact same distribution for any two secret keys `sk₁, sk₂`. -/
theorem dealBLSKeys_vk_uniform
    (params : Shamir.Params (ZMod (P.G₀.order desc)) Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) (sk₁ sk₂ : ZMod (P.G₀.order desc)) :
    (PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun coeffs (i : I) => (dealBLSKeys (P := P) (desc := desc) params coeffs sk₁).vk i) =
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun coeffs (i : I) => (dealBLSKeys (P := P) (desc := desc) params coeffs sk₂).vk i) := by
  classical
  have hmap (sk : ZMod (P.G₀.order desc)) :
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun coeffs (i : I) => (dealBLSKeys (P := P) (desc := desc) params coeffs sk).vk i) =
        ((PMF.uniformOfFintype (Shamir.Randomness params)).map
            (fun coeffs (i : I) => Shamir.share params coeffs sk i)).map
          (fun s (i : I) => blsPubKey (P := P) (desc := desc) (s i)) := by
    rw [PMF.map_comp]
    rfl
  rw [hmap sk₁, hmap sk₂, dealBLSKeys_threshold_secrecy params I hI sk₁,
    dealBLSKeys_threshold_secrecy params I hI sk₂]

/-- Algebraic partial-signature simulatability (Boldyreva PKC 2003; [BonehShoup2023],
Section 22.5.2): given any `t` corrupt parties `L` (`params.threshold ≤ L.card`), any party `i`'s
honest partial signature `blsSign (share params coeffs sk i) hm` is a fixed Lagrange combination of
the aggregate signature `blsSign sk hm` and the partial signatures of `L`. -/
theorem blsPartialSig_of_agg_and_shares [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order desc)) Party)
    (coeffs : Shamir.Randomness params) (sk : ZMod (P.G₀.order desc))
    {L : Finset Party} (hL : params.threshold ≤ L.card) (i : Party) (hm : P.G₀.Carrier desc) :
    blsSign (Shamir.share params coeffs sk i) hm =
      (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval (params.point i) •
          blsSign sk hm +
        ∑ l ∈ L, (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l)).eval
            (params.point i) •
          blsSign (Shamir.share params coeffs sk l) hm :=
  Shamir.share_smul_eq_eval_basis_smul_add_sum params coeffs sk hL i hm

end Threshold

section RogueKey

variable {P : PairingGroupFamily} {desc : P.G₀.Desc}

/-- Naive 2-party additive BLS multi-signature verification without proofs-of-possession: checks
`blsVerify (pk₁ + pk₂) hm σ`. -/
@[expose] def naiveMultisigVerify (pk₁ pk₂ : P.G₁.Carrier desc)
    (hm σ : P.G₀.Carrier desc) : Bool :=
  blsVerify (pk₁ + pk₂) hm σ

theorem naiveMultisigVerify_honest (sk₁ sk₂ : ZMod (P.G₀.order desc))
    (hm : P.G₀.Carrier desc) :
    naiveMultisigVerify (blsPubKey (P := P) (desc := desc) sk₁)
      (blsPubKey (P := P) (desc := desc) sk₂) hm
      (blsSign sk₁ hm + blsSign sk₂ hm) = true := by
  rw [naiveMultisigVerify, blsVerify_eq_true_iff]
  simp only [blsSign, blsPubKey, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]

/-- Adversarial rogue public key canceling `pkHonest`: `skAdv • g₁ - pkHonest`. -/
@[expose] def rogueKeyPK (pkHonest : P.G₁.Carrier desc) (skAdv : ZMod (P.G₀.order desc)) :
    P.G₁.Carrier desc :=
  blsPubKey skAdv - pkHonest

/-- Adversarial rogue signature on `hm` using only `skAdv` (without knowing `pkHonest`'s secret
key): `skAdv • hm`. -/
@[expose] def rogueKeySig (skAdv : ZMod (P.G₀.order desc)) (hm : P.G₀.Carrier desc) :
    P.G₀.Carrier desc :=
  blsSign skAdv hm

/-- **Rogue-Key Attack against naive additive BLS multi-signatures:** for ANY honest public key
`pkHonest` (whose secret key is unknown to the adversary) and any adversarial secret scalar `skAdv`,
registering `rogueKeyPK pkHonest skAdv` allows `rogueKeySig skAdv hm` to pass `naiveMultisigVerify`
on EVERY message hash `hm`. -/
theorem rogueKeyForge (pkHonest : P.G₁.Carrier desc) (skAdv : ZMod (P.G₀.order desc))
    (hm : P.G₀.Carrier desc) :
    naiveMultisigVerify pkHonest (rogueKeyPK pkHonest skAdv) hm (rogueKeySig skAdv hm) = true := by
  rw [naiveMultisigVerify, rogueKeyPK, rogueKeySig, add_sub_cancel]
  exact blsVerify_blsSign skAdv hm

end RogueKey

end Cslib.Crypto.Protocols.ThresholdBLS
