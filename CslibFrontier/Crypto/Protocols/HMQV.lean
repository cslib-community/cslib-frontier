/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# HMQV Two-Message Implicitly Authenticated Diffie–Hellman Key Exchange

This module formalizes the algebraic core, key-agreement completeness, exact `PMF` uniformity
properties, and classical textbook boundary/attack behaviors of the **HMQV** two-message
implicitly authenticated key-exchange protocol of Krawczyk (CRYPTO 2005), extending MQV
(Menezes–Qu–Vanstone, DCC 2003), over an additive `ZMod q`-module `G` with base point `g : G`:

* Each party holds static keys `(a, A = a • g)` and `(b, B = b • g)` and exchanges fresh
  ephemeral public keys `X = x • g` and `Y = y • g`.
* Given explicit identity-tagged challenges `H : G → Id → ZMod q` (`d = H X idB`,
  `e = H Y idA`), the initiator derives `initiatorKey g H idA idB a x B Y = (x + d * a) •
  (Y + e • B)` and the responder derives `responderKey g H idA idB b y A X = (y + e * b) •
  (X + d • A)`.
* **Exact algebraic agreement (`initiatorKey_eq_responderKey`)**: over arbitrary `ZMod q`,
  honest execution agrees on `sharedKey g H idA idB a x b y = ((x + d * a) * (y + e * b)) • g`,
  and collapses to plain ephemeral Diffie–Hellman `(x * y) • g` when `d = e = 0`.
* **Exact `PMF` uniformity (`[Fact q.Prime]`, `Fintype.card G = q`)**:
  - **Fixed-challenge ephemeral uniformity (`map_fixedChalKey_ephemeral_uniform`)**: for any
    fixed challenge scalar `d : ZMod q` and nonzero peer term `peerTerm ≠ 0` (such as
    `Y + e • B ≠ 0`), sampling ephemeral exponent `x` uniformly over `ZMod q` yields exact
    `PMF.uniformOfFintype G` for `(x + d * a) • peerTerm`, even if static keys `a, b` and peer
    ephemeral `y` are compromised (forward secrecy and KCI resilience).
  - **Static-key fallback uniformity (`map_initiatorKey_static_uniform`)**: for fixed `x`, if
    `H (x • g) idB ≠ 0` and `Y + H Y idA • B ≠ 0`, sampling Alice's static secret `a` uniformly
    over `ZMod q` yields exact `PMF.uniformOfFintype G` for `initiatorKey`, even if `x` leaks.
* **Negative boundaries**: zero-point cancellation (`Y + e • B = 0` forces `initiatorKey = 0`),
  static-key dropout when `H (x • g) idB = 0`, and identity-free reflection (`H _ id₁ = H _ id₂`
  with `A = B`, `X = Y`).

## Scope

This module captures the algebraic and fixed-challenge exact `PMF` distribution properties of
single-session HMQV over an additive `ZMod q`-module. In `map_fixedChalKey_ephemeral_uniform`,
the challenge scalar `d` is held fixed rather than recomputing `H (x • g) idB` as a function of
`x` (whereas `map_initiatorKey_static_uniform` applies directly to `initiatorKey` because
`H (x • g) idB` is independent of `a`). Computational Gap-DH / CDH hardness, full CK / eCK
multi-session AKE security models, random-oracle modeling of `H`, subgroup/cofactor checks, and
PPT encodings are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.HMQV.effExp`: party effective exponent
  `eph + H (eph • g) peerId * static`.
* `Cslib.Crypto.Protocols.HMQV.sharedKey`: symmetric honest session key
  `(effExp g H idB a x * effExp g H idA b y) • g`.
* `Cslib.Crypto.Protocols.HMQV.initiatorKey`,
  `Cslib.Crypto.Protocols.HMQV.responderKey`: initiator and responder key-derivation maps.
* `Cslib.Crypto.Protocols.HMQV.fixedChalKey`: fixed-challenge key-derivation map
  `(x + d * a) • peerTerm`.

## Main results

* `Cslib.Crypto.Protocols.HMQV.initiatorKey_eq_sharedKey`,
  `Cslib.Crypto.Protocols.HMQV.responderKey_eq_sharedKey`,
  `Cslib.Crypto.Protocols.HMQV.initiatorKey_eq_responderKey`: exact HMQV key agreement over
  arbitrary `q : ℕ`.
* `Cslib.Crypto.Protocols.HMQV.sharedKey_dh_collapse`: collapse to `(x * y) • g` when both
  challenges vanish.
* `Cslib.Crypto.Protocols.HMQV.initiatorKey_indep_static_of_chal_zero`: vanishing challenge drops
  the static key `a`.
* `Cslib.Crypto.Protocols.HMQV.initiatorKey_eq_zero_of_cancel`: zero peer term forces key `0`.
* `Cslib.Crypto.Protocols.HMQV.reflection_eq_sq`: reflection under identity-blind `H`.
* `Cslib.Crypto.Protocols.HMQV.map_fixedChalKey_ephemeral_uniform`: exact `PMF.uniformOfFintype G`
  under uniform ephemeral exponent `x` for fixed challenge `d` and `peerTerm ≠ 0`.
* `Cslib.Crypto.Protocols.HMQV.map_initiatorKey_static_uniform`: exact `PMF.uniformOfFintype G`
  under uniform static secret `a` when `H (x • g) idB ≠ 0` and `Y + H Y idA • B ≠ 0`.

## References

* Krawczyk, H. (2005). "HMQV: A high-performance secure Diffie-Hellman protocol." CRYPTO 2005.
* Law, L., Menezes, A., Qu, M., Solinas, J., and Vanstone, S. (2003). "An efficient protocol for
  authenticated key agreement." *Designs, Codes and Cryptography*.
-/

public section

namespace Cslib.Crypto.Protocols.HMQV

open Cslib.Probability

section Definitions

variable {q : ℕ} {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Effective HMQV exponent `eph + H (eph • g) peerId * static`. -/
@[expose] def effExp (g : G) (H : G → Id → ZMod q) (peerId : Id) (static eph : ZMod q) :
    ZMod q :=
  eph + H (eph • g) peerId * static

/-- Symmetric shared session key `(effExp g H idB a x * effExp g H idA b y) • g`. -/
@[expose] def sharedKey (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x b y : ZMod q) : G :=
  (effExp g H idB a x * effExp g H idA b y) • g

/-- Initiator key derivation `(x + H (x • g) idB * a) • (Y + H Y idA • B)` given Alice's
secrets `(a, x)`, identities `(idA, idB)`, and Bob's public values `(B, Y)`. -/
@[expose] def initiatorKey (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x : ZMod q)
    (B Y : G) : G :=
  (x + H (x • g) idB * a) • (Y + H Y idA • B)

/-- Responder key derivation `(y + H (y • g) idA * b) • (X + H X idB • A)` given Bob's secrets
`(b, y)`, identities `(idA, idB)`, and Alice's public values `(A, X)`. -/
@[expose] def responderKey (g : G) (H : G → Id → ZMod q) (idA idB : Id) (b y : ZMod q)
    (A X : G) : G :=
  (y + H (y • g) idA * b) • (X + H X idB • A)

/-- Key-derivation function for a fixed challenge scalar `d : ZMod q` and peer combination
`peerTerm : G`. -/
@[expose] def fixedChalKey (d a : ZMod q) (peerTerm : G) (x : ZMod q) : G :=
  (x + d * a) • peerTerm

end Definitions

section Algebra

variable {q : ℕ} {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Under honest public keys `B = b • g` and `Y = y • g`, `initiatorKey` equals `sharedKey`. -/
theorem initiatorKey_eq_sharedKey (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    initiatorKey g H idA idB a x (b • g) (y • g) = sharedKey g H idA idB a x b y := by
  simp only [initiatorKey, sharedKey, effExp, smul_smul, ← add_smul]

/-- Under honest public keys `A = a • g` and `X = x • g`, `responderKey` equals `sharedKey`. -/
theorem responderKey_eq_sharedKey (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    responderKey g H idA idB b y (a • g) (x • g) = sharedKey g H idA idB a x b y := by
  simp only [responderKey, sharedKey, effExp, smul_smul, ← add_smul]
  rw [mul_comm (y + H (y • g) idA * b)]

/-- **Exact HMQV key agreement**: over any modulus `q : ℕ`, honest initiator and responder
derive the identical session key. -/
theorem initiatorKey_eq_responderKey (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    initiatorKey g H idA idB a x (b • g) (y • g) =
      responderKey g H idA idB b y (a • g) (x • g) :=
  (initiatorKey_eq_sharedKey g H idA idB a x b y).trans
    (responderKey_eq_sharedKey g H idA idB a x b y).symm

/-- When both HMQV challenges vanish (`d = e = 0`), `sharedKey` collapses to the plain
ephemeral Diffie–Hellman key `(x * y) • g`. -/
theorem sharedKey_dh_collapse (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x b y : ZMod q)
    (hd : H (x • g) idB = 0) (he : H (y • g) idA = 0) :
    sharedKey g H idA idB a x b y = (x * y) • g := by
  simp [sharedKey, effExp, hd, he]

/-- If `H (x • g) idB = 0`, Alice's static secret `a` drops out of `initiatorKey`. -/
theorem initiatorKey_indep_static_of_chal_zero (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a₁ a₂ x : ZMod q) (B Y : G) (hd : H (x • g) idB = 0) :
    initiatorKey g H idA idB a₁ x B Y = initiatorKey g H idA idB a₂ x B Y := by
  simp [initiatorKey, hd]

/-- **Zero-point / cancellation boundary**: if an adversary picks `Y` cancelling `H Y idA • B`
(i.e. `Y + H Y idA • B = 0`), `initiatorKey` collapses to `0` regardless of `(a, x)`. -/
theorem initiatorKey_eq_zero_of_cancel (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x : ZMod q) (B Y : G) (hCancel : Y + H Y idA • B = 0) :
    initiatorKey g H idA idB a x B Y = 0 := by
  simp [initiatorKey, hCancel]

/-- **Identity-free reflection boundary**: if `H` ignores the peer identity (`∀ P i j, H P i =
H P j`), reflecting `(B, Y) = (a • g, x • g)` back at Alice yields the squared effective exponent
`((effExp g H idB a x) ^ 2) • g` on both sides. -/
theorem reflection_eq_sq (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x : ZMod q)
    (hBlind : ∀ P i j, H P i = H P j) :
    initiatorKey g H idA idB a x (a • g) (x • g) = ((effExp g H idB a x) ^ 2) • g ∧
      responderKey g H idA idB a x (a • g) (x • g) = ((effExp g H idB a x) ^ 2) • g := by
  have hS : sharedKey g H idA idB a x a x = ((effExp g H idB a x) ^ 2) • g := by
    simp [sharedKey, effExp, hBlind (x • g) idA idB, sq]
  exact ⟨(initiatorKey_eq_sharedKey g H idA idB a x a x).trans hS,
    (responderKey_eq_sharedKey g H idA idB a x a x).trans hS⟩

end Algebra

section Uniformity

variable {q : ℕ} [Fact q.Prime] {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G]

private theorem uniformOfFintype_map_affSmul (hcard : Fintype.card G = q) (s c : ZMod q)
    (hc : c ≠ 0) (peerTerm : G) (hpeer : peerTerm ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun z => (s + c * z) • peerTerm) =
      PMF.uniformOfFintype G := by
  let act : ZMod q →+ G := LinearMap.toAddMonoidHom ((LinearMap.lsmul (ZMod q) G).flip peerTerm)
  have hinj : Function.Injective act := smul_left_injective (ZMod q) hpeer
  have hbij : Function.Bijective act :=
    (Fintype.bijective_iff_injective_and_card act).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  have hcomp :
      (fun z : ZMod q => (s + c * z) • peerTerm) =
        act ∘ (Equiv.addLeft s ∘ Equiv.mulLeft₀ c hc) := rfl
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (Equiv.mulLeft₀ c hc),
    PMF.uniformOfFintype_map_equiv (Equiv.addLeft s)]
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom act hbij.surjective

/-- **Fixed-challenge ephemeral uniformity**: for fixed challenge scalar `d : ZMod q`, arbitrary
static secret `a : ZMod q`, and any nonzero peer combination `peerTerm ≠ 0`, sampling Alice's
ephemeral exponent `x` uniformly over `ZMod q` induces the exact uniform distribution on `G`. -/
theorem map_fixedChalKey_ephemeral_uniform (hcard : Fintype.card G = q) (d a : ZMod q)
    (peerTerm : G) (hpeer : peerTerm ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fixedChalKey d a peerTerm) =
      PMF.uniformOfFintype G := by
  have hfun : fixedChalKey d a peerTerm = fun x => (d * a + 1 * x) • peerTerm := by
    funext x
    simp [fixedChalKey, add_comm]
  rw [hfun]
  exact uniformOfFintype_map_affSmul hcard (d * a) 1 one_ne_zero peerTerm hpeer

/-- **Static-key fallback uniformity**: for any fixed ephemeral exponent `x : ZMod q` whose
challenge `H (x • g) idB` is nonzero and any peer values `(B, Y)` with `Y + H Y idA • B ≠ 0`,
sampling Alice's static secret `a` uniformly over `ZMod q` induces the exact uniform distribution
on `G` for `initiatorKey`. -/
theorem map_initiatorKey_static_uniform (hcard : Fintype.card G = q) (g : G)
    (H : G → Id → ZMod q) (idA idB : Id) (x : ZMod q) (B Y : G)
    (hd : H (x • g) idB ≠ 0) (hpeer : Y + H Y idA • B ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun a => initiatorKey g H idA idB a x B Y) =
      PMF.uniformOfFintype G := by
  exact uniformOfFintype_map_affSmul hcard x (H (x • g) idB) hd (Y + H Y idA • B) hpeer

end Uniformity

end Cslib.Crypto.Protocols.HMQV
