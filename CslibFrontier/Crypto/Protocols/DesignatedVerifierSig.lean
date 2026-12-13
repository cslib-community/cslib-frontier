/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Algebra.Module.TwoRepresentations
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.FieldTheory.Finite.Basic

/-!
# Designated-verifier signatures: a compact Schnorr OR-proof construction

This module formalizes the compact four-scalar Fiat–Shamir Schnorr OR-proof formulation of a
**designated-verifier signature (DVS)** over an additive `ZMod q`-module `G` with generator
`g : G` and explicit challenge function `H : G → G → G → G → M → ZMod q`. It contains the
definitions, completeness, unconditional perfect non-transferability
(`signDist_eq_simSignDist`) and algebraic two-fork extraction (game-level non-transferability
lives in `CslibFrontier/Crypto/Protocols/DesignatedVerifierSig/Concrete.lean`). It does not prove
unforgeability (EUF-CMA) or any other computational security property (tracked under #5293).

Designated-verifier proofs were introduced by Jakobsson, Sako, and Impagliazzo (EUROCRYPT 1996),
who build them from the OR-proofs of [CramerDamgardSchoenmakers1994] and give a non-interactive
construction from trapdoor commitments. The construction formalized here is not that one: it is
the standard compact formulation with signatures `(c₁, s₁, c₂, s₂)`, obtained from a Schnorr
OR-proof by the Fiat–Shamir transform.

## Protocol overview

Using the additive Schnorr convention `s • g = R + c • pk` (so `R = s • g - c • pk`) of
`Cslib.Crypto.Protocols.SigmaProtocol.SchnorrIdentification`, a signer with key pair
`(skS, pkS = skS • g)` signs a message `m : M` for a designated verifier with key pair
`(skV, pkV = skV • g)` by issuing a non-interactive OR-proof of knowledge of either `skS` or `skV`:

1. `commitOfSig g pkS pkV sig` recovers the two commitments
   `R₁ = sig.s₁ • g - sig.c₁ • pkS` and `R₂ = sig.s₂ • g - sig.c₂ • pkV`.
2. `verify g H pkS pkV m sig` checks `sig.c₁ + sig.c₂ = H pkS pkV R₁ R₂ m`.
3. `sign g H skS pkV m rand` simulates branch 2 with `(cSim, sSim)` (`R₂ = sSim • g - cSim • pkV`),
   commits `R₁ = r • g` on branch 1, hashes `c = H pkS pkV R₁ R₂ m`, and sets `c₁ = c - cSim`,
   `s₁ = r + c₁ * skS`.
4. `simSign g H pkS skV m rand` simulates branch 1 with `(cSim, sSim)` and completes branch 2 using
   only `skV` (zero knowledge of `skS`).

Whereas `Cslib.Crypto.Protocols.SigmaProtocol.orProof` in
`CslibFrontier/Crypto/Protocols/SigmaProtocol/Composition.lean` models interactive OR-composition
of abstract Sigma protocols with a verifier-supplied challenge and product transcripts, this module
formalizes the compact non-interactive `(c₁, s₁, c₂, s₂)` designated-verifier signature
construction with commitment recovery and direct `H`-binding.

## Scope

* Completeness of both `sign` and `simSign` (`verify_sign`, `verify_simSign`) and injectivity of
  `sign` (`sign_injective`) hold for every `q : ℕ` and every `ZMod q`-module `G`.
* Perfect non-transferability (`signDist_eq_simSignDist`) and the exact point-mass formula
  (`signDist_apply_sign`) require only `[NeZero q]`; they hold unconditionally for **every** fixed
  challenge function `H` (without modeling `H` as a random oracle), every message `m`, and every
  `skS, skV : ZMod q` whenever `pkS = skS • g` and `pkV = skV • g`.
* Two-fork extraction (`extract_sk_of_fork`, `extract_eq_sk_of_fork`) operates on two transcripts
  sharing `commitOfSig g pkS pkV` with distinct total challenges `sig.c₁ + sig.c₂ ≠ sig'.c₁ +
  sig'.c₂` over `[Fact q.Prime]`.
* No section or theorem numbers of Jakobsson, Sako, and Impagliazzo (EUROCRYPT 1996) are cited.
* Strong designated-verifier signatures (SDVS, hiding signatures from third parties via
  verifier-keyed verification), computational EUF-CMA unforgeability, random-oracle rewinding /
  forking lemmas, and PPT word-level encodings are outside the scope of this module (#5293).

## Main definitions

* `Cslib.Crypto.Protocols.DesignatedVerifierSig.DVSSig`: compact signature `(c₁, s₁, c₂, s₂)`.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.CommitPair`: recovered commitment pair `(R₁, R₂)`.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.Rand`: signing/simulation randomness
  `(r, cSim, sSim)`.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.commitOfSig`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.verify`: commitment recovery and verification
  predicate (with decidable instance).
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.sign`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.simSign`: real signing (using `skS`) and
  designated-verifier simulation (using `skV`).
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.signDist`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.simSignDist`: exact `PMF` output distributions
  under uniform `Rand q`.

## Main results

* `Cslib.Crypto.Protocols.DesignatedVerifierSig.commitOfSig_sign`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.verify_sign`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.commitOfSig_simSign`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.verify_simSign`: commitment recovery and exact
  completeness for both `sign` and `simSign`.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.sign_injective`: `sign` is injective in its
  randomness `Rand q`.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.signDist_eq_simSignDist`: unconditional perfect
  non-transferability (`signDist = simSignDist` for every fixed `H` and `m`).
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.signDist_apply_sign`: every honest (hence also
  every simulated) signature occurs with exact probability `(q ^ 3)⁻¹`.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.verify_of_mem_support_signDist`: every signature in
  the support of `signDist` satisfies `verify`.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.extract_sk_of_fork`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.extract_eq_sk_of_fork`: two-fork extraction of a
  discrete logarithm witness for either `pkS` or `pkV` (and exact equality with `skS` or `skV`
  when `g ≠ 0`).
-/

public section

namespace Cslib.Crypto.Protocols.DesignatedVerifierSig

open Cslib.Probability
open scoped ENNReal

/-! ### 1. Core data structures and operations -/

/-- Compact designated-verifier signature `(c₁, s₁, c₂, s₂)` over `ZMod q`. -/
@[ext] structure DVSSig (q : ℕ) where
  /-- Challenge share for the signer branch. -/
  c₁ : ZMod q
  /-- Response for the signer branch. -/
  s₁ : ZMod q
  /-- Challenge share for the designated-verifier branch. -/
  c₂ : ZMod q
  /-- Response for the designated-verifier branch. -/
  s₂ : ZMod q

/-- Handwritten `DecidableEq` on `DVSSig` so client `decide` proofs unfold across `module`
boundaries. -/
instance instDecidableEqDVSSig {q : ℕ} : DecidableEq (DVSSig q)
  | ⟨a₁, b₁, c₁, d₁⟩, ⟨a₂, b₂, c₂, d₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        if hc : c₁ = c₂ then
          if hd : d₁ = d₂ then
            isTrue (by rw [ha, hb, hc, hd])
          else
            isFalse (fun h => hd (congrArg DVSSig.s₂ h))
        else
          isFalse (fun h => hc (congrArg DVSSig.c₂ h))
      else
        isFalse (fun h => hb (congrArg DVSSig.s₁ h))
    else
      isFalse (fun h => ha (congrArg DVSSig.c₁ h))

/-- Pair of branch commitments `(R₁, R₂)` recovered from a `DVSSig`. -/
@[ext] structure CommitPair (G : Type*) where
  /-- Signer-branch commitment `R₁ = s₁ • g - c₁ • pkS`. -/
  R₁ : G
  /-- Designated-verifier-branch commitment `R₂ = s₂ • g - c₂ • pkV`. -/
  R₂ : G

/-- Handwritten `DecidableEq` on `CommitPair` so client `decide` proofs unfold across `module`
boundaries. -/
instance instDecidableEqCommitPair {G : Type*} [DecidableEq G] : DecidableEq (CommitPair G)
  | ⟨r₁, r₂⟩, ⟨r₁', r₂'⟩ =>
    if h₁ : r₁ = r₁' then
      if h₂ : r₂ = r₂' then
        isTrue (by rw [h₁, h₂])
      else
        isFalse (fun h => h₂ (congrArg CommitPair.R₂ h))
    else
      isFalse (fun h => h₁ (congrArg CommitPair.R₁ h))

/-- Randomness `(r, cSim, sSim)` in `ZMod q` consumed by `sign` and `simSign`. -/
@[ext] structure Rand (q : ℕ) where
  /-- Commitment nonce for the real (witness-known) branch. -/
  r : ZMod q
  /-- Simulated challenge for the opposite branch. -/
  cSim : ZMod q
  /-- Simulated response for the opposite branch. -/
  sSim : ZMod q

/-- Explicit equivalence between `Rand q` and `ZMod q × (ZMod q × ZMod q)`. -/
private def randEquiv (q : ℕ) : Rand q ≃ ZMod q × (ZMod q × ZMod q) where
  toFun rand := (rand.r, (rand.cSim, rand.sSim))
  invFun
    | (r, (cSim, sSim)) => ⟨r, cSim, sSim⟩
  left_inv
    | ⟨_, _, _⟩ => rfl
  right_inv
    | (_, (_, _)) => rfl

@[no_expose] instance instFintypeRand {q : ℕ} [NeZero q] : Fintype (Rand q) :=
  Fintype.ofEquiv (ZMod q × (ZMod q × ZMod q)) (randEquiv q).symm

instance instNonemptyRand {q : ℕ} : Nonempty (Rand q) :=
  ⟨⟨0, 0, 0⟩⟩

section Algebraic

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Recover the commitment pair `(s₁ • g - c₁ • pkS, s₂ • g - c₂ • pkV)` from `sig`. -/
@[expose] def commitOfSig (g pkS pkV : G) (sig : DVSSig q) : CommitPair G :=
  ⟨sig.s₁ • g - sig.c₁ • pkS, sig.s₂ • g - sig.c₂ • pkV⟩

/-- Designated-verifier signature verification: `sig.c₁ + sig.c₂ = H pkS pkV R₁ R₂ m` for the
commitments `(R₁, R₂) = commitOfSig g pkS pkV sig`. -/
@[expose] def verify (g : G) (H : G → G → G → G → M → ZMod q) (pkS pkV : G) (m : M)
    (sig : DVSSig q) : Prop :=
  sig.c₁ + sig.c₂ =
    H pkS pkV (commitOfSig g pkS pkV sig).R₁ (commitOfSig g pkS pkV sig).R₂ m

instance instDecidableVerify (g : G) (H : G → G → G → G → M → ZMod q) (pkS pkV : G) (m : M)
    (sig : DVSSig q) : Decidable (verify g H pkS pkV m sig) :=
  inferInstanceAs
    (Decidable (sig.c₁ + sig.c₂ =
      H pkS pkV (commitOfSig g pkS pkV sig).R₁ (commitOfSig g pkS pkV sig).R₂ m))

/-- Real signing using the signer's secret key `skS` and the verifier's public key `pkV`:
simulates branch 2 with `(rand.cSim, rand.sSim)` and closes branch 1 with `rand.r` and `skS`. -/
@[expose] def sign (g : G) (H : G → G → G → G → M → ZMod q)
    (skS : ZMod q) (pkV : G) (m : M) (rand : Rand q) : DVSSig q :=
  ⟨H (skS • g) pkV (rand.r • g) (rand.sSim • g - rand.cSim • pkV) m - rand.cSim,
    rand.r + (H (skS • g) pkV (rand.r • g) (rand.sSim • g - rand.cSim • pkV) m - rand.cSim) * skS,
    rand.cSim,
    rand.sSim⟩

/-- Designated-verifier simulation using `pkS` and the verifier's secret key `skV` (no knowledge of
`skS`): simulates branch 1 with `(rand.cSim, rand.sSim)` and closes branch 2 with `rand.r` and
`skV`. -/
@[expose] def simSign (g : G) (H : G → G → G → G → M → ZMod q)
    (pkS : G) (skV : ZMod q) (m : M) (rand : Rand q) : DVSSig q :=
  ⟨rand.cSim,
    rand.sSim,
    H pkS (skV • g) (rand.sSim • g - rand.cSim • pkS) (rand.r • g) m - rand.cSim,
    rand.r + (H pkS (skV • g) (rand.sSim • g - rand.cSim • pkS) (rand.r • g) m - rand.cSim) * skV⟩

/-! ### 2. Completeness and randomness injectivity -/

private theorem smul_add_mul_sub (g : G) (r c sk : ZMod q) :
    (r + c * sk) • g - c • (sk • g) = r • g := by
  rw [add_smul, mul_smul, add_sub_cancel_right]

private theorem smul_sub_mul (g : G) (s c sk : ZMod q) :
    (s - c * sk) • g = s • g - c • (sk • g) := by
  rw [sub_smul, mul_smul]

/-- Commitment recovery on a real signature `sign g H skS pkV m rand`. -/
theorem commitOfSig_sign (g : G) (H : G → G → G → G → M → ZMod q)
    (skS : ZMod q) (pkV : G) (m : M) (rand : Rand q) :
    commitOfSig g (skS • g) pkV (sign g H skS pkV m rand) =
      ⟨rand.r • g, rand.sSim • g - rand.cSim • pkV⟩ := by
  ext
  · exact smul_add_mul_sub g rand.r _ skS
  · rfl

/-- **Completeness of `sign`**: every honest signature passes `verify`. -/
theorem verify_sign (g : G) (H : G → G → G → G → M → ZMod q)
    (skS : ZMod q) (pkV : G) (m : M) (rand : Rand q) :
    verify g H (skS • g) pkV m (sign g H skS pkV m rand) := by
  rw [verify, commitOfSig_sign]
  exact sub_add_cancel _ _

/-- Commitment recovery on a simulated signature `simSign g H pkS skV m rand`. -/
theorem commitOfSig_simSign (g : G) (H : G → G → G → G → M → ZMod q)
    (pkS : G) (skV : ZMod q) (m : M) (rand : Rand q) :
    commitOfSig g pkS (skV • g) (simSign g H pkS skV m rand) =
      ⟨rand.sSim • g - rand.cSim • pkS, rand.r • g⟩ := by
  ext
  · rfl
  · exact smul_add_mul_sub g rand.r _ skV

/-- **Completeness of `simSign`**: every verifier-simulated signature passes `verify`. -/
theorem verify_simSign (g : G) (H : G → G → G → G → M → ZMod q)
    (pkS : G) (skV : ZMod q) (m : M) (rand : Rand q) :
    verify g H pkS (skV • g) m (simSign g H pkS skV m rand) := by
  rw [verify, commitOfSig_simSign]
  exact add_sub_cancel _ _

/-- `sign` is injective in its randomness `rand : Rand q` (for any `q : ℕ` and any `g : G`). -/
theorem sign_injective (g : G) (H : G → G → G → G → M → ZMod q)
    (skS : ZMod q) (pkV : G) (m : M) :
    Function.Injective (sign g H skS pkV m) := by
  intro r₁ r₂ heq
  have hc₁ : (sign g H skS pkV m r₁).c₁ = (sign g H skS pkV m r₂).c₁ := congrArg DVSSig.c₁ heq
  have hs₁ : (sign g H skS pkV m r₁).s₁ = (sign g H skS pkV m r₂).s₁ := congrArg DVSSig.s₁ heq
  have hcSim : r₁.cSim = r₂.cSim := congrArg DVSSig.c₂ heq
  have hsSim : r₁.sSim = r₂.sSim := congrArg DVSSig.s₂ heq
  ext
  · change r₁.r + (sign g H skS pkV m r₁).c₁ * skS = r₂.r + (sign g H skS pkV m r₂).c₁ * skS at hs₁
    rw [hc₁] at hs₁
    exact add_right_cancel hs₁
  · exact hcSim
  · exact hsSim

end Algebraic

/-! ### 3. Unconditional `PMF` perfect non-transferability -/

section NonTransferability

variable {q : ℕ} [NeZero q] {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Output distribution of `sign` under uniform randomness `Rand q`. -/
noncomputable def signDist (g : G) (H : G → G → G → G → M → ZMod q)
    (skS : ZMod q) (pkV : G) (m : M) : PMF (DVSSig q) :=
  (PMF.uniformOfFintype (Rand q)).map (sign g H skS pkV m)

/-- Output distribution of `simSign` under uniform randomness `Rand q`. -/
noncomputable def simSignDist (g : G) (H : G → G → G → G → M → ZMod q)
    (pkS : G) (skV : ZMod q) (m : M) : PMF (DVSSig q) :=
  (PMF.uniformOfFintype (Rand q)).map (simSign g H pkS skV m)

private def toSimRand (g : G) (H : G → G → G → G → M → ZMod q)
    (skS skV : ZMod q) (m : M) (rand : Rand q) : Rand q :=
  ⟨rand.sSim - rand.cSim * skV,
    H (skS • g) (skV • g) (rand.r • g) (rand.sSim • g - rand.cSim • (skV • g)) m - rand.cSim,
    rand.r +
      (H (skS • g) (skV • g) (rand.r • g) (rand.sSim • g - rand.cSim • (skV • g)) m - rand.cSim) *
        skS⟩

private def toSignRand (g : G) (H : G → G → G → G → M → ZMod q)
    (skS skV : ZMod q) (m : M) (rand : Rand q) : Rand q :=
  ⟨rand.sSim - rand.cSim * skS,
    H (skS • g) (skV • g) (rand.sSim • g - rand.cSim • (skS • g)) (rand.r • g) m - rand.cSim,
    rand.r +
      (H (skS • g) (skV • g) (rand.sSim • g - rand.cSim • (skS • g)) (rand.r • g) m - rand.cSim) *
        skV⟩

private def swapBranchEquiv (g : G) (H : G → G → G → G → M → ZMod q)
    (skS skV : ZMod q) (m : M) : Rand q ≃ Rand q where
  toFun := toSimRand g H skS skV m
  invFun := toSignRand g H skS skV m
  left_inv rand := by
    ext <;> simp only [toSignRand, toSimRand, smul_add_mul_sub, smul_sub_mul] <;> ring
  right_inv rand := by
    ext <;> simp only [toSimRand, toSignRand, smul_add_mul_sub, smul_sub_mul] <;> ring

omit [NeZero q] in
private theorem simSign_toSimRand (g : G) (H : G → G → G → G → M → ZMod q)
    (skS skV : ZMod q) (m : M) (rand : Rand q) :
    simSign g H (skS • g) skV m (toSimRand g H skS skV m rand) =
      sign g H skS (skV • g) m rand := by
  ext
  · rfl
  · rfl
  · dsimp only [simSign, sign, toSimRand]
    rw [smul_add_mul_sub, smul_sub_mul]
    ring
  · dsimp only [simSign, sign, toSimRand]
    rw [smul_add_mul_sub, smul_sub_mul]
    ring

/-- **Unconditional perfect non-transferability**: when `pkS = skS • g` and `pkV = skV • g`, the
real signing distribution `signDist` and the verifier-simulated distribution `simSignDist` are
identical `PMF`s for every fixed challenge function `H` and every message `m` (zero random-oracle
assumption needed). -/
theorem signDist_eq_simSignDist (g : G) (H : G → G → G → G → M → ZMod q)
    (skS skV : ZMod q) (m : M) :
    signDist g H skS (skV • g) m = simSignDist g H (skS • g) skV m := by
  rw [signDist, simSignDist]
  relabel_uniform (swapBranchEquiv g H skS skV m) with rand
  exact (simSign_toSimRand g H skS skV m rand).symm

/-- Exact point mass of any produced signature under `signDist`: `((q : ℝ≥0∞) ^ 3)⁻¹`. -/
theorem signDist_apply_sign (g : G) (H : G → G → G → G → M → ZMod q)
    (skS : ZMod q) (pkV : G) (m : M) (rand : Rand q) :
    signDist g H skS pkV m (sign g H skS pkV m rand) = ((q : ℝ≥0∞) ^ 3)⁻¹ := by
  have hcard : Fintype.card (Rand q) = q ^ 3 := by
    rw [Fintype.card_congr (randEquiv q), Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  rw [signDist, Probability.PMF.map_apply_of_injective _ (sign_injective g H skS pkV m),
    PMF.uniformOfFintype_apply, hcard, Nat.cast_pow]

/-- Every signature in the support of `signDist` satisfies `verify`. -/
theorem verify_of_mem_support_signDist (g : G) (H : G → G → G → G → M → ZMod q)
    (skS : ZMod q) (pkV : G) (m : M) {sig : DVSSig q}
    (hsig : sig ∈ (signDist g H skS pkV m).support) :
    verify g H (skS • g) pkV m sig := by
  obtain ⟨rand, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hsig
  exact verify_sign g H skS pkV m rand

end NonTransferability

/-! ### 4. Two-fork algebraic witness extraction -/

section Extraction

variable {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

private theorem extract_branch {g pk : G} {c c' s s' : ZMod q}
    (hR : s • g - c • pk = s' • g - c' • pk) (hc : c ≠ c') :
    ((s - s') * (c - c')⁻¹) • g = pk := by
  rw [mul_comm]
  exact inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq (sub_eq_sub_iff_add_eq_add.mp hR).symm hc

/-- **Two-fork witness extraction**: given two signatures `sig` and `sig'` recovering the same
commitment pair `commitOfSig g pkS pkV` with distinct total challenges
`sig.c₁ + sig.c₂ ≠ sig'.c₁ + sig'.c₂`, one of the two branches has distinct challenge shares and
yields a discrete logarithm witness for `pkS` or `pkV`. -/
theorem extract_sk_of_fork {g pkS pkV : G} {sig sig' : DVSSig q}
    (hcomm : commitOfSig g pkS pkV sig = commitOfSig g pkS pkV sig')
    (hne : sig.c₁ + sig.c₂ ≠ sig'.c₁ + sig'.c₂) :
    (sig.c₁ ≠ sig'.c₁ ∧ ((sig.s₁ - sig'.s₁) * (sig.c₁ - sig'.c₁)⁻¹) • g = pkS) ∨
      (sig.c₂ ≠ sig'.c₂ ∧ ((sig.s₂ - sig'.s₂) * (sig.c₂ - sig'.c₂)⁻¹) • g = pkV) := by
  by_cases hc₁ : sig.c₁ = sig'.c₁
  · right
    have hc₂ : sig.c₂ ≠ sig'.c₂ := fun h => hne (by rw [hc₁, h])
    exact ⟨hc₂, extract_branch (congrArg CommitPair.R₂ hcomm) hc₂⟩
  · left
    exact ⟨hc₁, extract_branch (congrArg CommitPair.R₁ hcomm) hc₁⟩

/-- **Exact secret-key recovery from a fork**: when `g ≠ 0`, `pkS = skS • g`, and `pkV = skV • g`,
two transcripts with the same commitment pair and distinct total challenges recover either `skS`
or `skV` exactly. -/
theorem extract_eq_sk_of_fork {g : G} (hg : g ≠ 0) {skS skV : ZMod q} {sig sig' : DVSSig q}
    (hcomm : commitOfSig g (skS • g) (skV • g) sig = commitOfSig g (skS • g) (skV • g) sig')
    (hne : sig.c₁ + sig.c₂ ≠ sig'.c₁ + sig'.c₂) :
    (sig.c₁ ≠ sig'.c₁ ∧ (sig.s₁ - sig'.s₁) * (sig.c₁ - sig'.c₁)⁻¹ = skS) ∨
      (sig.c₂ ≠ sig'.c₂ ∧ (sig.s₂ - sig'.s₂) * (sig.c₂ - sig'.c₂)⁻¹ = skV) := by
  rcases extract_sk_of_fork hcomm hne with ⟨hc₁, hw₁⟩ | ⟨hc₂, hw₂⟩
  · exact Or.inl ⟨hc₁, smul_left_injective (ZMod q) hg hw₁⟩
  · exact Or.inr ⟨hc₂, smul_left_injective (ZMod q) hg hw₂⟩

end Extraction

end Cslib.Crypto.Protocols.DesignatedVerifierSig
