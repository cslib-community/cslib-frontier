/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform

/-!
# Schnorr adaptor signatures

Formalizes the algebraic and finite-distribution core of Schnorr adaptor signatures (Poelstra,
2017; Aumayr, Ersoy, Erwig, Faust, Hostáková, Maffei, Moreno-Sanchez, and Riahi, EUROCRYPT 2021)
over an additive `ZMod q`-module `G` with base point `g : G` and explicit challenge function
`H : G → G → M → ZMod q` taking `(pk, R_adapted, m)`.

## Main definitions

* `Cslib.Crypto.Protocols.AdaptorSig.SchnorrSig`,
  `Cslib.Crypto.Protocols.AdaptorSig.PreSig`: standard Schnorr signature and adaptor pre-signature
  structures with computable equality.
* `Cslib.Crypto.Protocols.AdaptorSig.schnorrSign`, `Cslib.Crypto.Protocols.AdaptorSig.verify`,
  `Cslib.Crypto.Protocols.AdaptorSig.verifyBool`: standard Schnorr signing and verification.
* `Cslib.Crypto.Protocols.AdaptorSig.preSign`, `Cslib.Crypto.Protocols.AdaptorSig.preVerify`,
  `Cslib.Crypto.Protocols.AdaptorSig.preVerifyBool`, `Cslib.Crypto.Protocols.AdaptorSig.adapt`,
  `Cslib.Crypto.Protocols.AdaptorSig.extract`, `Cslib.Crypto.Protocols.AdaptorSig.adaptEquiv`:
  pre-signing, pre-verification, witness adaptation, witness extraction, and equivalence.
* `Cslib.Crypto.Protocols.AdaptorSig.preSignAt`,
  `Cslib.Crypto.Protocols.AdaptorSig.preSimAt`,
  `Cslib.Crypto.Protocols.AdaptorSig.preSignAtProb`,
  `Cslib.Crypto.Protocols.AdaptorSig.preSimAtProb`,
  `Cslib.Crypto.Protocols.AdaptorSig.preSignAdaptProb`,
  `Cslib.Crypto.Protocols.AdaptorSig.schnorrSignProb`: fixed-challenge and adapted-signature
  `PMF` distributions.

## Main results

* `Cslib.Crypto.Protocols.AdaptorSig.preVerify_preSign`,
  `Cslib.Crypto.Protocols.AdaptorSig.verify_adapt_of_preVerify`: pre-signature correctness and
  adaptor completeness from any valid pre-signature.
* `Cslib.Crypto.Protocols.AdaptorSig.extract_adapt`,
  `Cslib.Crypto.Protocols.AdaptorSig.extract_smul_eq_of_verify`,
  `Cslib.Crypto.Protocols.AdaptorSig.extract_eq_of_verify`: exact witness extraction.
* `Cslib.Crypto.Protocols.AdaptorSig.preVerify_of_verify_sub`: reverse adaptation from a valid
  signature.
* `Cslib.Crypto.Protocols.AdaptorSig.atomicSwap_extract_and_adapt`: cross-chain atomic-swap
  witness transfer across two independent Schnorr chains.
* `Cslib.Crypto.Protocols.AdaptorSig.preSignAtProb_eq_preSimAtProb`,
  `Cslib.Crypto.Protocols.AdaptorSig.preSignAdaptProb_eq_schnorrSignProb`: fixed-challenge SHVZK
  and exact marginal unlinkability of adapted signatures from standard Schnorr signatures.

## Scope

Purely algebraic and finite-`PMF` formalization over additive `ZMod q`-modules `G`. Computational
unforgeability, arbitrary-adversary witness extractability, random-oracle rewinding (forking lemma),
and full atomic-swap UC security are out of scope.

## References

* A. Poelstra, *Adaptor Signatures and Atomic Swaps from Scriptless Scripts*, 2017.
* L. Aumayr, O. Ersoy, A. Erwig, S. Faust, K. Hostáková, M. Maffei, P. Moreno-Sanchez, and
  S. Riahi, *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*,
  EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.Protocols.AdaptorSig

open Cslib.Probability

section Types

/-- A standard Schnorr signature `(R, s)`. -/
structure SchnorrSig (G : Type*) (q : ℕ) where
  /-- Nonce commitment. -/
  R : G
  /-- Response scalar. -/
  s : ZMod q

/-- Extensionality for `SchnorrSig`. -/
@[ext] theorem SchnorrSig.ext {G : Type*} {q : ℕ} {a b : SchnorrSig G q}
    (hR : a.R = b.R) (hs : a.s = b.s) : a = b := by
  cases a
  cases b
  simp only at hR hs
  rw [hR, hs]

/-- Handwritten decidable equality for `SchnorrSig` so `decide` reduces cleanly. -/
instance instDecidableEqSchnorrSig {G : Type*} {q : ℕ} [DecidableEq G] :
    DecidableEq (SchnorrSig G q) :=
  fun a b =>
    if hR : a.R = b.R then
      if hs : a.s = b.s then isTrue (SchnorrSig.ext hR hs)
      else isFalse fun h => hs (by cases h; rfl)
    else isFalse fun h => hR (by cases h; rfl)

/-- A Schnorr adaptor pre-signature `(R, sHat)` locked to a statement point `T`. -/
structure PreSig (G : Type*) (q : ℕ) where
  /-- Pre-signature nonce commitment. -/
  R : G
  /-- Pre-signature response scalar. -/
  sHat : ZMod q

/-- Extensionality for `PreSig`. -/
@[ext] theorem PreSig.ext {G : Type*} {q : ℕ} {a b : PreSig G q}
    (hR : a.R = b.R) (hs : a.sHat = b.sHat) : a = b := by
  cases a
  cases b
  simp only at hR hs
  rw [hR, hs]

/-- Handwritten decidable equality for `PreSig` so `decide` reduces cleanly. -/
instance instDecidableEqPreSig {G : Type*} {q : ℕ} [DecidableEq G] :
    DecidableEq (PreSig G q) :=
  fun a b =>
    if hR : a.R = b.R then
      if hs : a.sHat = b.sHat then isTrue (PreSig.ext hR hs)
      else isFalse fun h => hs (by cases h; rfl)
    else isFalse fun h => hR (by cases h; rfl)

end Types

section Operations

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Standard Schnorr signing with secret key `sk`, message `m`, and nonce `r`. -/
@[expose] def schnorrSign (g : G) (H : G → G → M → ZMod q) (sk : ZMod q) (m : M) (r : ZMod q) :
    SchnorrSig G q :=
  ⟨r • g, r + H (sk • g) (r • g) m * sk⟩

/-- Standard Schnorr verification predicate: `sig.s • g = sig.R + H pk sig.R m • pk`. -/
@[expose] def verify (g : G) (H : G → G → M → ZMod q) (pk : G) (m : M) (sig : SchnorrSig G q) :
    Prop :=
  sig.s • g = sig.R + H pk sig.R m • pk

/-- Computable `Decidable` instance for `verify`. -/
instance instDecidableVerify [DecidableEq G] (g : G) (H : G → G → M → ZMod q) (pk : G) (m : M)
    (sig : SchnorrSig G q) : Decidable (verify g H pk m sig) :=
  inferInstanceAs (Decidable (sig.s • g = sig.R + H pk sig.R m • pk))

/-- Computable Boolean standard Schnorr verifier. -/
@[expose] def verifyBool [DecidableEq G] (g : G) (H : G → G → M → ZMod q) (pk : G) (m : M)
    (sig : SchnorrSig G q) : Bool :=
  decide (sig.s • g = sig.R + H pk sig.R m • pk)

/-- `verifyBool` holds if and only if `verify` holds. -/
theorem verifyBool_eq_true_iff [DecidableEq G] (g : G) (H : G → G → M → ZMod q) (pk : G) (m : M)
    (sig : SchnorrSig G q) :
    verifyBool g H pk m sig = true ↔ verify g H pk m sig := by
  simp only [verifyBool, verify, decide_eq_true_eq]

/-- Schnorr adaptor pre-signing under statement point `T`, secret key `sk`, message `m`, and
nonce `r`. -/
@[expose] def preSign (g : G) (H : G → G → M → ZMod q) (sk : ZMod q) (m : M) (T : G)
    (r : ZMod q) : PreSig G q :=
  ⟨r • g, r + H (sk • g) (r • g + T) m * sk⟩

/-- Schnorr adaptor pre-verification predicate:
`ps.sHat • g = ps.R + H pk (ps.R + T) m • pk`. -/
@[expose] def preVerify (g : G) (H : G → G → M → ZMod q) (pk : G) (m : M) (T : G)
    (ps : PreSig G q) : Prop :=
  ps.sHat • g = ps.R + H pk (ps.R + T) m • pk

/-- Computable `Decidable` instance for `preVerify`. -/
instance instDecidablePreVerify [DecidableEq G] (g : G) (H : G → G → M → ZMod q) (pk : G) (m : M)
    (T : G) (ps : PreSig G q) : Decidable (preVerify g H pk m T ps) :=
  inferInstanceAs (Decidable (ps.sHat • g = ps.R + H pk (ps.R + T) m • pk))

/-- Computable Boolean Schnorr adaptor pre-verifier. -/
@[expose] def preVerifyBool [DecidableEq G] (g : G) (H : G → G → M → ZMod q) (pk : G) (m : M)
    (T : G) (ps : PreSig G q) : Bool :=
  decide (ps.sHat • g = ps.R + H pk (ps.R + T) m • pk)

/-- `preVerifyBool` holds if and only if `preVerify` holds. -/
theorem preVerifyBool_eq_true_iff [DecidableEq G] (g : G) (H : G → G → M → ZMod q) (pk : G)
    (m : M) (T : G) (ps : PreSig G q) :
    preVerifyBool g H pk m T ps = true ↔ preVerify g H pk m T ps := by
  simp only [preVerifyBool, preVerify, decide_eq_true_eq]

/-- Adapt a pre-signature `ps` with secret witness `t : ZMod q` (for statement `T = t • g`). -/
@[expose] def adapt (g : G) (ps : PreSig G q) (t : ZMod q) : SchnorrSig G q :=
  ⟨ps.R + t • g, ps.sHat + t⟩

/-- Extract a witness scalar from a pre-signature `ps` and adapted signature `sig`. -/
@[expose] def extract (ps : PreSig G q) (sig : SchnorrSig G q) : ZMod q :=
  sig.s - ps.sHat

/-- Bijection between pre-signatures and full signatures induced by witness `t : ZMod q`. -/
@[expose] def adaptEquiv (g : G) (t : ZMod q) : PreSig G q ≃ SchnorrSig G q where
  toFun ps := adapt g ps t
  invFun sig := ⟨sig.R - t • g, sig.s - t⟩
  left_inv ps := by
    ext
    · simp only [adapt, add_sub_cancel_right]
    · simp only [adapt, add_sub_cancel_right]
  right_inv sig := by
    ext
    · simp only [adapt, sub_add_cancel]
    · simp only [adapt, sub_add_cancel]

/-- Explicit-challenge pre-signature transcript `(r • g, r + c * sk)`. -/
@[expose] def preSignAt (g : G) (sk c r : ZMod q) : PreSig G q :=
  ⟨r • g, r + c * sk⟩

/-- Explicit-challenge zero-knowledge pre-signature simulator `(sHat • g - c • pk, sHat)`. -/
@[expose] def preSimAt (g : G) (pk : G) (c sHat : ZMod q) : PreSig G q :=
  ⟨sHat • g - c • pk, sHat⟩

end Operations

section Algebra

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Honest standard Schnorr signatures verify. -/
theorem verify_schnorrSign (g : G) (H : G → G → M → ZMod q) (sk : ZMod q) (m : M) (r : ZMod q) :
    verify g H (sk • g) m (schnorrSign g H sk m r) := by
  simp only [verify, schnorrSign, add_smul, mul_smul]

/-- Pre-signature correctness: `preSign` always satisfies `preVerify`. -/
theorem preVerify_preSign (g : G) (H : G → G → M → ZMod q) (sk : ZMod q) (m : M) (T : G)
    (r : ZMod q) :
    preVerify g H (sk • g) m T (preSign g H sk m T r) := by
  simp only [preVerify, preSign, add_smul, mul_smul]

/-- Adaptor completeness: adapting any valid pre-signature for `T = t • g` using witness `t`
produces a valid Schnorr signature. -/
theorem verify_adapt_of_preVerify {g : G} {H : G → G → M → ZMod q} {pk : G} {m : M} {t : ZMod q}
    {ps : PreSig G q} (hpre : preVerify g H pk m (t • g) ps) :
    verify g H pk m (adapt g ps t) := by
  rw [verify, adapt, add_smul, hpre, add_right_comm]

/-- Extracting from `adapt g ps t` returns `t` exactly. -/
theorem extract_adapt (g : G) (ps : PreSig G q) (t : ZMod q) :
    extract ps (adapt g ps t) = t := by
  simp only [extract, adapt, add_sub_cancel_left]

/-- Reverse adaptation: subtracting `t` from any valid Schnorr signature `sig` produces a valid
pre-signature for `T = t • g` (`(adaptEquiv g t).symm sig`). -/
theorem preVerify_of_verify_sub {g : G} {H : G → G → M → ZMod q} {pk : G} {m : M} {t : ZMod q}
    {sig : SchnorrSig G q} (hsig : verify g H pk m sig) :
    preVerify g H pk m (t • g) ((adaptEquiv g t).symm sig) := by
  rw [preVerify, adaptEquiv]
  simp only [Equiv.coe_fn_symm_mk, sub_add_cancel, sub_smul]
  rw [hsig, add_sub_right_comm]

/-- General witness-point extraction: for any valid pre-signature `ps` under `T` and any valid
signature `sig` with adapted nonce `sig.R = ps.R + T`, `(extract ps sig) • g = T`. -/
theorem extract_smul_eq_of_verify {g : G} {H : G → G → M → ZMod q} {pk : G} {m : M} {T : G}
    {ps : PreSig G q} {sig : SchnorrSig G q}
    (hpre : preVerify g H pk m T ps) (hsig : verify g H pk m sig) (hR : sig.R = ps.R + T) :
    (extract ps sig) • g = T := by
  rw [extract, sub_smul, hsig, hpre, hR]
  abel

/-- Exact witness scalar extraction over prime order `q` when `g ≠ 0`: any valid pre-signature
`ps` under `t • g` and valid signature `sig` sharing `sig.R = ps.R + t • g` extract `t`. -/
theorem extract_eq_of_verify [Fact q.Prime] {g : G} (hg : g ≠ 0) {H : G → G → M → ZMod q}
    {pk : G} {m : M} {t : ZMod q} {ps : PreSig G q} {sig : SchnorrSig G q}
    (hpre : preVerify g H pk m (t • g) ps) (hsig : verify g H pk m sig)
    (hR : sig.R = ps.R + t • g) :
    extract ps sig = t := by
  have hsmul : (extract ps sig - t) • g = 0 := by
    rw [sub_smul, extract_smul_eq_of_verify hpre hsig hR, sub_self]
  by_contra hne
  have hsub : extract ps sig - t ≠ 0 := sub_ne_zero.mpr hne
  exact hg (by
    calc g = (extract ps sig - t)⁻¹ • ((extract ps sig - t) • g) := by
          rw [smul_smul, inv_mul_cancel₀ hsub, one_smul]
      _ = 0 := by rw [hsmul, smul_zero])

/-- Two-party cross-chain atomic-swap transfer: given Alice's pre-signature `psA` on chain `(G₁,
g₁, H₁, pkA, mA)` and Bob's pre-signature `psB` on chain `(G₂, g₂, H₂, pkB, mB)` both locked to
the same witness `t`, any valid signature `sigB` on chain 2 with `sigB.R = psB.R + t • g₂` reveals
`t` (`extract psB sigB = t`) and makes `adapt g₁ psA (extract psB sigB)` verify on chain 1. -/
theorem atomicSwap_extract_and_adapt [Fact q.Prime]
    {G₁ G₂ M₁ M₂ : Type*} [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    {g₁ : G₁} {g₂ : G₂} (hg₂ : g₂ ≠ 0)
    {H₁ : G₁ → G₁ → M₁ → ZMod q} {H₂ : G₂ → G₂ → M₂ → ZMod q}
    {pkA : G₁} {pkB : G₂} {mA : M₁} {mB : M₂} {t : ZMod q}
    {psA : PreSig G₁ q} {psB : PreSig G₂ q} {sigB : SchnorrSig G₂ q}
    (hpsA : preVerify g₁ H₁ pkA mA (t • g₁) psA)
    (hpsB : preVerify g₂ H₂ pkB mB (t • g₂) psB)
    (hsigB : verify g₂ H₂ pkB mB sigB)
    (hRB : sigB.R = psB.R + t • g₂) :
    extract psB sigB = t ∧
      verify g₁ H₁ pkA mA (adapt g₁ psA (extract psB sigB)) := by
  have hext : extract psB sigB = t := extract_eq_of_verify hg₂ hpsB hsigB hRB
  refine ⟨hext, ?_⟩
  rw [hext]
  exact verify_adapt_of_preVerify hpsA

end Algebra

section Probabilistic

variable {q : ℕ} [NeZero q] {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Distribution of fixed-challenge pre-signatures `preSignAt g sk c r` for uniform `r`. -/
@[expose] noncomputable def preSignAtProb (g : G) (sk c : ZMod q) : PMF (PreSig G q) :=
  (PMF.uniformOfFintype (ZMod q)).map (preSignAt g sk c)

/-- Distribution of fixed-challenge simulated pre-signatures `preSimAt g pk c sHat` for uniform
`sHat`. -/
@[expose] noncomputable def preSimAtProb (g : G) (pk : G) (c : ZMod q) : PMF (PreSig G q) :=
  (PMF.uniformOfFintype (ZMod q)).map (preSimAt g pk c)

/-- Exact fixed-challenge SHVZK of `preSignAt`: `preSignAtProb` and `preSimAtProb` are identical
`PMF` distributions for `pk = sk • g`. -/
theorem preSignAtProb_eq_preSimAtProb (g : G) (sk c : ZMod q) :
    preSignAtProb g sk c = preSimAtProb g (sk • g) c := by
  rw [preSignAtProb, preSimAtProb]
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_add_right (c * sk), PMF.map_comp]
  congr 1
  funext r
  simp only [Function.comp_apply, preSignAt, preSimAt, add_smul, mul_smul, add_sub_cancel_right]

/-- Distribution of adapted signatures `adapt g (preSign g H sk m (t • g) r) t` for uniform
`r : ZMod q`. -/
@[expose] noncomputable def preSignAdaptProb (g : G) (H : G → G → M → ZMod q) (sk : ZMod q)
    (m : M) (t : ZMod q) : PMF (SchnorrSig G q) :=
  (PMF.uniformOfFintype (ZMod q)).map fun r => adapt g (preSign g H sk m (t • g) r) t

/-- Distribution of standard Schnorr signatures `schnorrSign g H sk m r` for uniform
`r : ZMod q`. -/
@[expose] noncomputable def schnorrSignProb (g : G) (H : G → G → M → ZMod q) (sk : ZMod q)
    (m : M) : PMF (SchnorrSig G q) :=
  (PMF.uniformOfFintype (ZMod q)).map (schnorrSign g H sk m)

/-- Exact marginal unlinkability: for every fixed witness `t : ZMod q`, adapting `preSign` with
`t` over uniform `r` has the same `PMF` distribution as a fresh standard Schnorr signature (note
that observing both `ps` and `sig` jointly reveals `t = extract ps sig`). -/
theorem preSignAdaptProb_eq_schnorrSignProb (g : G) (H : G → G → M → ZMod q) (sk : ZMod q)
    (m : M) (t : ZMod q) :
    preSignAdaptProb g H sk m t = schnorrSignProb g H sk m := by
  rw [preSignAdaptProb, schnorrSignProb]
  have heq : (fun r => adapt g (preSign g H sk m (t • g) r) t) =
      fun r => schnorrSign g H sk m (r + t) := by
    funext r
    simp only [adapt, preSign, schnorrSign, add_smul]
    congr 1
    ring
  rw [heq]
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_add_right t, PMF.map_comp]
  rfl

end Probabilistic

end Cslib.Crypto.Protocols.AdaptorSig
