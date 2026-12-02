/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.Uniform

/-!
# Joux One-Round Tripartite Diffie–Hellman Key Exchange: algebraic and marginal-PMF core

Algebraic formalization of Joux's one-round three-party Diffie–Hellman protocol over bilinear
pairings (Joux, ANTS 2000; *Journal of Cryptology*, 2004; Boneh and Shoup, 2023). Groups are
written additively as `ZMod q`-modules (`a • g` represents `g ^ a`, `u + v` is the group operation,
and `0` is the identity), matching `CslibFrontier/Crypto/Computational/Pairing.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.TripartiteDH.Params`: symmetric (Type-1) bilinear pairing parameters
  with generator `g` and symmetric pairing `pair`.
* `Cslib.Crypto.Protocols.TripartiteDH.Params.deriveKey` and
  `Cslib.Crypto.Protocols.TripartiteDH.Params.sharedKey`: symmetric key derivation from two peer
  broadcasts and canonical three-exponent shared key `(a * b * c) • pair g g`.
* `Cslib.Crypto.Protocols.TripartiteDH.AsymPublicKey`: named two-group broadcast key `(left, right)`
  for asymmetric (Type-2/Type-3) pairings.
* `Cslib.Crypto.Protocols.TripartiteDH.AsymParams`: asymmetric bilinear pairing parameters over
  distinct source `ZMod q`-modules `G₁` and `G₂` with generators `g₁` and `g₂`.
* `Cslib.Crypto.Protocols.TripartiteDH.Params.toAsym`: views symmetric parameters as asymmetric
  parameters with `G₁ = G₂ = G`.
* `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.pubKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.deriveKey`, and
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.sharedKey`: asymmetric broadcast key generation,
  key derivation, and canonical tripartite shared key `(a * b * c) • pair g₁ g₂`.

## Main results

* `Cslib.Crypto.Protocols.TripartiteDH.Params.deriveKey_eq_sharedKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.Params.deriveKey_comm`, and
  `Cslib.Crypto.Protocols.TripartiteDH.Params.deriveKey_three_way_eq`: exact three-party key
  agreement and peer-argument symmetry for arbitrary modulus `q`.
* `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.deriveKey_eq_sharedKey` and
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.deriveKey_three_way_eq`: asymmetric three-party
  agreement for arbitrary modulus `q`.
* `Cslib.Crypto.Protocols.TripartiteDH.Params.map_sharedKey_fst_uniform`,
  `Cslib.Crypto.Protocols.TripartiteDH.Params.map_sharedKey_snd_uniform`,
  `Cslib.Crypto.Protocols.TripartiteDH.Params.map_sharedKey_thd_uniform`,
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.map_sharedKey_fst_uniform`,
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.map_sharedKey_snd_uniform`, and
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.map_sharedKey_thd_uniform`: marginal uniformity
  for prime `q` with `|GT| = q` and non-degenerate generator pairing—sampling any single party's
  exponent uniformly conditioned on fixed nonzero peer exponents produces a uniformly distributed
  key on `GT` (not joint indistinguishability given public broadcasts).
* `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.sharedKey_eq_zero_of_zero`,
  `Cslib.Crypto.Protocols.TripartiteDH.Params.sharedKey_eq_zero_of_zero`,
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.sharedKey_eq_zero_of_pair_zero`,
  `Cslib.Crypto.Protocols.TripartiteDH.Params.sharedKey_eq_zero_of_pair_zero`, and
  `Cslib.Crypto.Protocols.TripartiteDH.AsymParams.sharedKey_eq_zero_of_mul_eq_zero`,
  `Cslib.Crypto.Protocols.TripartiteDH.Params.sharedKey_eq_zero_of_mul_eq_zero`: zero-exponent,
  degenerate-pairing, and zero-divisor key-collapse boundaries.
* `Cslib.Crypto.Protocols.TripartiteDH.Params.deriveKey_mitm_split`: active man-in-the-middle
  substitution `b' ≠ b` makes Alice, Carol, and the attacker share `sharedKey a b' c` while
  honest Bob derives a distinct key when `q` is prime and `a, c, pair g g ≠ 0`.

## Scope

This module models algebraic correctness, marginal `PMF` key uniformity, degenerate boundaries, and
active man-in-the-middle desynchronization over `ZMod q`-modules. Computational word encodings and
polynomial-time execution (compare `PairingGroupFamily` in
`CslibFrontier/Crypto/Computational/Pairing.lean`), passive eavesdropper security under the
decisional bilinear Diffie–Hellman (DBDH) assumption (marginal uniformity does not imply joint
indistinguishability given `a • g`, `b • g`, and `c • g`), and authenticated key-exchange signatures
are out of scope.
-/

public section

namespace Cslib.Crypto.Protocols.TripartiteDH

open Cslib.Probability
open Cslib.Probability.PMF (uniformOfFintype_map_addHom)

/-! ### Pairing Parameters and Key Derivation -/

/-- Symmetric (Type-1) pairing parameters over `ZMod q`-modules `G` and `GT`. -/
structure Params (G GT : Type*) (q : ℕ) [AddCommGroup G] [Module (ZMod q) G]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Public source generator `g`. -/
  g : G
  /-- Bilinear symmetric pairing map `G × G → GT`. -/
  pair : G →ₗ[ZMod q] G →ₗ[ZMod q] GT
  /-- Pairing symmetry `pair u v = pair v u`. -/
  pair_symm : ∀ u v, pair u v = pair v u

/-- Two-component round-1 broadcast key `(left, right) : G₁ × G₂` for asymmetric pairings. -/
@[ext] structure AsymPublicKey (G₁ G₂ : Type*) where
  /-- Component in the first source group `G₁`. -/
  left : G₁
  /-- Component in the second source group `G₂`. -/
  right : G₂

instance {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂] :
    DecidableEq (AsymPublicKey G₁ G₂) := fun a b =>
  if h₁ : a.left = b.left then
    if h₂ : a.right = b.right then isTrue (AsymPublicKey.ext h₁ h₂)
    else isFalse fun h => h₂ (congrArg AsymPublicKey.right h)
  else isFalse fun h => h₁ (congrArg AsymPublicKey.left h)

/-- Asymmetric (Type-2/Type-3) pairing parameters over source `ZMod q`-modules `G₁`, `G₂` and
target `ZMod q`-module `GT`. -/
structure AsymParams (G₁ G₂ GT : Type*) (q : ℕ) [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Generator `g₁` of `G₁`. -/
  g₁ : G₁
  /-- Generator `g₂` of `G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing map `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

section Operations

variable {G G₁ G₂ GT : Type*} {q : ℕ}
variable [AddCommGroup G] [Module (ZMod q) G]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- View symmetric pairing parameters as asymmetric parameters with `G₁ = G₂ = G` and
`g₁ = g₂ = P.g`. -/
@[expose] def Params.toAsym (P : Params G GT q) : AsymParams G G GT q where
  g₁ := P.g
  g₂ := P.g
  pair := P.pair

/-- Compute a symmetric tripartite session key from secret exponent `sk` and peer public keys
`pk₁, pk₂`. -/
@[expose] def Params.deriveKey (P : Params G GT q) (sk : ZMod q) (pk₁ pk₂ : G) : GT :=
  sk • P.pair pk₁ pk₂

/-- Canonical symmetric tripartite shared key `(a * b * c) • P.pair P.g P.g`. -/
@[expose] def Params.sharedKey (P : Params G GT q) (a b c : ZMod q) : GT :=
  (a * b * c) • P.pair P.g P.g

/-- Publish an asymmetric round-1 broadcast `(r • A.g₁, r • A.g₂)`. -/
@[expose] def AsymParams.pubKey (A : AsymParams G₁ G₂ GT q) (r : ZMod q) : AsymPublicKey G₁ G₂ where
  left := r • A.g₁
  right := r • A.g₂

/-- Compute an asymmetric tripartite session key from secret exponent `sk` and peer broadcasts
`pk₁, pk₂`. -/
@[expose] def AsymParams.deriveKey (A : AsymParams G₁ G₂ GT q) (sk : ZMod q)
    (pk₁ pk₂ : AsymPublicKey G₁ G₂) : GT :=
  sk • A.pair pk₁.left pk₂.right

/-- Canonical asymmetric tripartite shared key `(a * b * c) • A.pair A.g₁ A.g₂`. -/
@[expose] def AsymParams.sharedKey (A : AsymParams G₁ G₂ GT q) (a b c : ZMod q) : GT :=
  (a * b * c) • A.pair A.g₁ A.g₂

end Operations

/-! ### Correctness and Three-Party Agreement -/

section Agreement

variable {G G₁ G₂ GT : Type*} {q : ℕ}
variable [AddCommGroup G] [Module (ZMod q) G]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Any party deriving a key from secret `r₁` and peer broadcasts `r₂ • g` and `r₃ • g` obtains
`P.sharedKey r₁ r₂ r₃`. -/
theorem Params.deriveKey_eq_sharedKey (P : Params G GT q) (r₁ r₂ r₃ : ZMod q) :
    P.deriveKey r₁ (r₂ • P.g) (r₃ • P.g) = P.sharedKey r₁ r₂ r₃ := by
  simp only [Params.deriveKey, Params.sharedKey, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  ring

/-- Swapping peer public keys leaves `Params.deriveKey` unchanged by pairing symmetry. -/
theorem Params.deriveKey_comm (P : Params G GT q) (sk : ZMod q) (pk₁ pk₂ : G) :
    P.deriveKey sk pk₁ pk₂ = P.deriveKey sk pk₂ pk₁ := by
  simp only [Params.deriveKey, P.pair_symm]

/-- All three symmetric parties (`a`, `b`, and `c`) derive the exact same session key. -/
theorem Params.deriveKey_three_way_eq (P : Params G GT q) (a b c : ZMod q) :
    P.deriveKey b (a • P.g) (c • P.g) = P.deriveKey a (b • P.g) (c • P.g) ∧
    P.deriveKey c (a • P.g) (b • P.g) = P.deriveKey a (b • P.g) (c • P.g) := by
  simp only [Params.deriveKey_eq_sharedKey, Params.sharedKey]
  refine ⟨?_, ?_⟩ <;> congr 1 <;> ring

/-- Any asymmetric party deriving a key from secret `r₁` and broadcasts `A.pubKey r₂`,
`A.pubKey r₃` obtains `A.sharedKey r₁ r₂ r₃`. -/
theorem AsymParams.deriveKey_eq_sharedKey (A : AsymParams G₁ G₂ GT q) (r₁ r₂ r₃ : ZMod q) :
    A.deriveKey r₁ (A.pubKey r₂) (A.pubKey r₃) = A.sharedKey r₁ r₂ r₃ := by
  simp only [AsymParams.deriveKey, AsymParams.pubKey, AsymParams.sharedKey, map_smul,
    LinearMap.smul_apply, smul_smul]
  congr 1
  ring

/-- All three asymmetric parties (`a`, `b`, and `c`) derive the exact same session key. -/
theorem AsymParams.deriveKey_three_way_eq (A : AsymParams G₁ G₂ GT q) (a b c : ZMod q) :
    A.deriveKey b (A.pubKey a) (A.pubKey c) = A.deriveKey a (A.pubKey b) (A.pubKey c) ∧
    A.deriveKey c (A.pubKey a) (A.pubKey b) = A.deriveKey a (A.pubKey b) (A.pubKey c) := by
  simp only [AsymParams.deriveKey_eq_sharedKey, AsymParams.sharedKey]
  refine ⟨?_, ?_⟩ <;> congr 1 <;> ring

end Agreement

/-! ### Marginal Key Uniformity -/

section Uniformity

private theorem map_mul_smul_uniform {GT : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup GT] [Module (ZMod q) GT] [Fintype GT]
    (hq : Fintype.card GT = q) {y : GT} (hy : y ≠ 0) {k : ZMod q} (hk : k ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun r => (r * k) • y) = PMF.uniformOfFintype GT := by
  have hky : k • y ≠ 0 := by
    intro h0
    exact hk (smul_left_injective (ZMod q) hy (h0.trans (zero_smul (ZMod q) y).symm))
  have hinj : Function.Injective fun r : ZMod q => r • (k • y) := smul_left_injective (ZMod q) hky
  have hsurj : Function.Surjective fun r : ZMod q => r • (k • y) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hq]⟩).surjective
  have hhom :
      (fun r : ZMod q => (r * k) • y) =
        AddMonoidHom.mk' (fun r : ZMod q => r • (k • y)) fun r₁ r₂ => add_smul r₁ r₂ (k • y) := by
    ext r
    simp only [AddMonoidHom.mk'_apply, mul_smul]
  rw [hhom]
  exact uniformOfFintype_map_addHom _ hsurj

variable {G G₁ G₂ GT : Type*} {q : ℕ} [Fact q.Prime]
variable [AddCommGroup G] [Module (ZMod q) G]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT] [Fintype GT]

/-- For prime `q` with `|GT| = q` and `A.pair A.g₁ A.g₂ ≠ 0`, a uniform first secret `a` makes
`A.sharedKey a b c` uniform on `GT` whenever `b ≠ 0` and `c ≠ 0`. -/
theorem AsymParams.map_sharedKey_fst_uniform (A : AsymParams G₁ G₂ GT q)
    (hq : Fintype.card GT = q) (hpair : A.pair A.g₁ A.g₂ ≠ 0)
    {b c : ZMod q} (hb : b ≠ 0) (hc : c ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun a => A.sharedKey a b c) = PMF.uniformOfFintype GT := by
  have hfn : (fun a => A.sharedKey a b c) = fun a => (a * (b * c)) • A.pair A.g₁ A.g₂ := by
    ext a
    simp only [AsymParams.sharedKey, mul_assoc]
  rw [hfn]
  exact map_mul_smul_uniform hq hpair (mul_ne_zero hb hc)

/-- A uniform second secret `b` makes `A.sharedKey a b c` uniform on `GT` whenever `a ≠ 0` and
`c ≠ 0`. -/
theorem AsymParams.map_sharedKey_snd_uniform (A : AsymParams G₁ G₂ GT q)
    (hq : Fintype.card GT = q) (hpair : A.pair A.g₁ A.g₂ ≠ 0)
    {a c : ZMod q} (ha : a ≠ 0) (hc : c ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun b => A.sharedKey a b c) = PMF.uniformOfFintype GT := by
  have hfn : (fun b => A.sharedKey a b c) = fun b => A.sharedKey b a c := by
    ext b
    simp only [AsymParams.sharedKey]
    congr 1
    ring
  rw [hfn]
  exact A.map_sharedKey_fst_uniform hq hpair ha hc

/-- A uniform third secret `c` makes `A.sharedKey a b c` uniform on `GT` whenever `a ≠ 0` and
`b ≠ 0`. -/
theorem AsymParams.map_sharedKey_thd_uniform (A : AsymParams G₁ G₂ GT q)
    (hq : Fintype.card GT = q) (hpair : A.pair A.g₁ A.g₂ ≠ 0)
    {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun c => A.sharedKey a b c) = PMF.uniformOfFintype GT := by
  have hfn : (fun c => A.sharedKey a b c) = fun c => A.sharedKey c a b := by
    ext c
    simp only [AsymParams.sharedKey]
    congr 1
    ring
  rw [hfn]
  exact A.map_sharedKey_fst_uniform hq hpair ha hb

/-- Symmetric marginal uniformity in the first secret `a` when `b ≠ 0` and `c ≠ 0`. -/
theorem Params.map_sharedKey_fst_uniform (P : Params G GT q)
    (hq : Fintype.card GT = q) (hpair : P.pair P.g P.g ≠ 0)
    {b c : ZMod q} (hb : b ≠ 0) (hc : c ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun a => P.sharedKey a b c) = PMF.uniformOfFintype GT :=
  P.toAsym.map_sharedKey_fst_uniform hq hpair hb hc

/-- Symmetric marginal uniformity in the second secret `b` when `a ≠ 0` and `c ≠ 0`. -/
theorem Params.map_sharedKey_snd_uniform (P : Params G GT q)
    (hq : Fintype.card GT = q) (hpair : P.pair P.g P.g ≠ 0)
    {a c : ZMod q} (ha : a ≠ 0) (hc : c ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun b => P.sharedKey a b c) = PMF.uniformOfFintype GT :=
  P.toAsym.map_sharedKey_snd_uniform hq hpair ha hc

/-- Symmetric marginal uniformity in the third secret `c` when `a ≠ 0` and `b ≠ 0`. -/
theorem Params.map_sharedKey_thd_uniform (P : Params G GT q)
    (hq : Fintype.card GT = q) (hpair : P.pair P.g P.g ≠ 0)
    {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun c => P.sharedKey a b c) = PMF.uniformOfFintype GT :=
  P.toAsym.map_sharedKey_thd_uniform hq hpair ha hb

end Uniformity

/-! ### Degenerate Boundaries and Active MitM Attack -/

section Boundaries

variable {G G₁ G₂ GT : Type*} {q : ℕ}
variable [AddCommGroup G] [Module (ZMod q) G]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- If any party chooses exponent `0`, the asymmetric shared key collapses to `0`. -/
theorem AsymParams.sharedKey_eq_zero_of_zero (A : AsymParams G₁ G₂ GT q) {a b c : ZMod q}
    (hz : a = 0 ∨ b = 0 ∨ c = 0) :
    A.sharedKey a b c = 0 := by
  rcases hz with rfl | rfl | rfl <;> simp [AsymParams.sharedKey]

/-- If any party chooses exponent `0`, the symmetric shared key collapses to `0`. -/
theorem Params.sharedKey_eq_zero_of_zero (P : Params G GT q) {a b c : ZMod q}
    (hz : a = 0 ∨ b = 0 ∨ c = 0) :
    P.sharedKey a b c = 0 :=
  P.toAsym.sharedKey_eq_zero_of_zero hz

/-- A degenerate asymmetric pairing (`A.pair A.g₁ A.g₂ = 0`) collapses all keys to `0`. -/
theorem AsymParams.sharedKey_eq_zero_of_pair_zero (A : AsymParams G₁ G₂ GT q)
    (hdeg : A.pair A.g₁ A.g₂ = 0) (a b c : ZMod q) :
    A.sharedKey a b c = 0 := by
  simp [AsymParams.sharedKey, hdeg]

/-- A degenerate symmetric pairing (`P.pair P.g P.g = 0`) collapses all keys to `0`. -/
theorem Params.sharedKey_eq_zero_of_pair_zero (P : Params G GT q)
    (hdeg : P.pair P.g P.g = 0) (a b c : ZMod q) :
    P.sharedKey a b c = 0 :=
  P.toAsym.sharedKey_eq_zero_of_pair_zero hdeg a b c

/-- Zero-divisor collapse for composite moduli: if `(a * b : ZMod q) = 0`, the asymmetric shared
key vanishes even when `a ≠ 0`, `b ≠ 0`, `c ≠ 0`, and `A.pair A.g₁ A.g₂ ≠ 0`. -/
theorem AsymParams.sharedKey_eq_zero_of_mul_eq_zero (A : AsymParams G₁ G₂ GT q) {a b : ZMod q}
    (hab : a * b = 0) (c : ZMod q) :
    A.sharedKey a b c = 0 := by
  simp [AsymParams.sharedKey, hab]

/-- Zero-divisor collapse for composite moduli in symmetric pairings: if `(a * b : ZMod q) = 0`,
`P.sharedKey a b c = 0`. -/
theorem Params.sharedKey_eq_zero_of_mul_eq_zero (P : Params G GT q) {a b : ZMod q}
    (hab : a * b = 0) (c : ZMod q) :
    P.sharedKey a b c = 0 :=
  P.toAsym.sharedKey_eq_zero_of_mul_eq_zero hab c

/-- Active man-in-the-middle attack against unauthenticated Joux tripartite DH: if an adversary
replaces Bob's broadcast `b • P.g` with `b' • P.g` (`b' ≠ b`), then Alice, Carol, and the attacker
all derive `P.sharedKey a b' c`, while honest Bob derives a strictly different key whenever `q` is
prime and `a ≠ 0`, `c ≠ 0`, and `P.pair P.g P.g ≠ 0`. -/
theorem Params.deriveKey_mitm_split [Fact q.Prime] (P : Params G GT q)
    (hpair : P.pair P.g P.g ≠ 0) {a b b' c : ZMod q}
    (ha : a ≠ 0) (hc : c ≠ 0) (hb : b' ≠ b) :
    P.deriveKey a (b' • P.g) (c • P.g) = P.sharedKey a b' c ∧
    P.deriveKey c (a • P.g) (b' • P.g) = P.sharedKey a b' c ∧
    P.deriveKey b' (a • P.g) (c • P.g) = P.sharedKey a b' c ∧
    P.deriveKey a (b' • P.g) (c • P.g) ≠ P.deriveKey b (a • P.g) (c • P.g) := by
  refine ⟨P.deriveKey_eq_sharedKey a b' c, ?_, ?_, ?_⟩
  · simp only [Params.deriveKey_eq_sharedKey, Params.sharedKey]
    congr 1
    ring
  · simp only [Params.deriveKey_eq_sharedKey, Params.sharedKey]
    congr 1
    ring
  · simp only [Params.deriveKey_eq_sharedKey, Params.sharedKey]
    intro heq
    rw [mul_comm b a] at heq
    have hmul : a * b' * c = a * b * c := smul_left_injective (ZMod q) hpair heq
    have hleft : b' * c = b * c := mul_left_cancel₀ ha (by simpa [mul_assoc] using hmul)
    exact hb (mul_right_cancel₀ hc hleft)

end Boundaries

end Cslib.Crypto.Protocols.TripartiteDH
