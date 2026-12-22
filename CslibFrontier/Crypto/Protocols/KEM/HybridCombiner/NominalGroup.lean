/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Algebra.Module.ZMod
import CslibFrontier.Tactic.SuppCases

/-!
# Nominal Group Interface for Hybrid PQ/T KEMs

This module formalizes the nominal-group abstraction of
[ConnollyBarnesGrubbs2026], Section 4.2 (`#groups`) and PR `#130` Section 5.7
(`#error-handling`), used by the `UG` and `CG` hybrid KEM frameworks.

A nominal group `NominalGroup Elem Scalar WireElem Seed SS` packages:
* a distinguished basis element `generator : Elem` (`g`),
* wire serialization and fallible decoding (`serializeElement`, `deserializeElement`),
* group exponentiation `expElem` lifting to fallible wire exponentiation `exp` (returning `none`
  when the input wire element fails to decode, matching [ConnollyBarnesGrubbs2026], Section 4.2
  and PR `#130` Section 5.7),
* deterministic fallible scalar derivation `randomScalar : Seed → Option Scalar` (capturing
  rejection-sampling exhaustion such as P-256 and P-384 in [ConnollyBarnes2026], Section 3.1.1)
  alongside an explicit probabilistic scalar sampler `sampleScalar : ProbComp Scalar`,
* fallible shared-secret extraction `elementToSharedSecret : Elem → Option SS` (capturing rejected
  group outputs such as the all-zero X25519 value in [ConnollyBarnesGrubbs2026], PR `#130`
  Section 4.2, or the point at infinity), and
* a valid-scalar predicate `validScalar : Scalar → Prop` enforcing that zero scalars are excluded
  from private keys ([ConnollyBarnesGrubbs2026], Section 4.2).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup`: abstract nominal group interface with
  fallible decoding, exponentiation, scalar derivation, and shared-secret extraction.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroupKeyPair`: named `(ek, dk)` record for a
  nominal-group key pair.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.expToElem`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.exp`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.dhSharedSecret`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.publicKey`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.deriveKeyPair`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.generateKeyPair`: derived wire-level
  exponentiation, Diffie–Hellman shared-secret computation, and key generation.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Lawful`: algebraic and serialization
  well-formedness for a nominal group.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Sizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.ByteWellFormed`: fixed byte-length
  parameters (`Nseed`, `Nscalar`, `Nelem`, `Nss`) and length invariants for byte-serialized groups.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.deriveKeyPair_eq_none_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.deriveKeyPair_eq_some_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.deriveKeyPair_ek_eq_publicKey`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Lawful.deriveKeyPair_valid`: exact
  specification and scalar-validity laws for deterministic nominal-group key derivation.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Lawful.serializeElement_injective`:
  canonical element serialization is injective.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Lawful.exp_publicKey_comm`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Lawful.dhSharedSecret_publicKey_comm`:
  Diffie–Hellman commutativity and exact shared-secret agreement on valid scalars.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Lawful.dhSharedSecret_publicKey_isSome`:
  ephemeral-static Diffie–Hellman shared-secret extraction succeeds on every pair of valid scalars.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.Lawful.of_zmodModule`: constructor for
  prime-order `ZMod p`-module groups (such as P-256 and P-384).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.NominalGroup.ByteWellFormed`: fixed-width byte-length
  invariants (`length_publicKey`, `length_of_exp_eq_some`, `length_of_dhSharedSecret_eq_some`).

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 4.2 (`#groups`) and PR `#130` Section 5.7
  (`#error-handling`).
* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnes2026], Sections 3.1.1 and 3.1.2.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability

/-- A nominal-group key pair pairing a serialized public group element (`ek`) with its private
scalar (`dk`). -/
@[ext] structure NominalGroupKeyPair (WireElem Scalar : Type) where
  /-- Serialized public group element `ek = Exp(g, dk)`. -/
  ek : WireElem
  /-- Private scalar `dk`. -/
  dk : Scalar
  deriving DecidableEq, Repr

/-- Abstract nominal group interface ([ConnollyBarnesGrubbs2026], Section 4.2 and PR `#130`
Section 5.7).

Group elements `Elem` serialize canonically to `WireElem`, while `deserializeElement` rejects
malformed or off-curve wire inputs with `none`, inducing fallible wire-level `exp`. Both
`randomScalar` (seed-based derivation, e.g. rejection sampling) and `elementToSharedSecret`
(e.g. X25519 all-zero output or point-at-infinity rejection) are explicitly fallible (`Option`).
-/
structure NominalGroup (Elem Scalar WireElem Seed SS : Type) where
  /-- Distinguished basis element `g`. -/
  generator : Elem
  /-- Canonical wire serialization of a valid group element (`SerializeElement`). -/
  serializeElement : Elem → WireElem
  /-- Fallible wire deserialization (`DeserializeElement`), returning `none` on invalid elements. -/
  deserializeElement : WireElem → Option Elem
  /-- Group exponentiation on valid group elements (`Exp(p, x)` on decoded elements). -/
  expElem : Elem → Scalar → Elem
  /-- Deterministic fallible scalar derivation from a seed (`RandomScalar(seed)`). -/
  randomScalar : Seed → Option Scalar
  /-- Probabilistic scalar sampler for honest key generation and ephemeral encapsulation. -/
  sampleScalar : ProbComp Scalar
  /-- Fallible shared-secret extraction (`ElementToSharedSecret(P)`), returning `none` on
  rejected elements (such as the all-zero X25519 output). -/
  elementToSharedSecret : Elem → Option SS
  /-- Predicate characterizing admissible (in particular, nonzero) private scalars. -/
  validScalar : Scalar → Prop

namespace NominalGroup

variable {Elem Scalar WireElem Seed SS : Type}

/-- Fallible exponentiation returning the decoded group element: returns `none` when `p` does not
decode to a valid group element. -/
@[expose] def expToElem (G : NominalGroup Elem Scalar WireElem Seed SS) (p : WireElem)
    (x : Scalar) : Option Elem :=
  (G.deserializeElement p).map (G.expElem · x)

/-- Fallible wire-level exponentiation `Group_T.Exp(p, x)` ([ConnollyBarnesGrubbs2026],
Section 4.2 and PR `#130` Section 5.7): returns `none` when `p` is an invalid group element. -/
@[expose] def exp (G : NominalGroup Elem Scalar WireElem Seed SS) (p : WireElem) (x : Scalar) :
    Option WireElem :=
  (G.expToElem p x).map G.serializeElement

/-- Fallible Diffie–Hellman shared-secret computation `ElementToSharedSecret(Exp(p, x))`:
returns `none` if `p` fails to decode or if `elementToSharedSecret` rejects the resulting
element. -/
@[expose] def dhSharedSecret (G : NominalGroup Elem Scalar WireElem Seed SS) (p : WireElem)
    (x : Scalar) : Option SS :=
  (G.expToElem p x).bind G.elementToSharedSecret

/-- Serialized public key `Exp(g, dk)` for a private scalar `dk`. -/
@[expose] def publicKey (G : NominalGroup Elem Scalar WireElem Seed SS) (dk : Scalar) : WireElem :=
  G.serializeElement (G.expElem G.generator dk)

/-- Deterministic nominal-group key derivation from a seed (`RandomScalar` followed by
`Exp(g, dk)`), returning `none` if `randomScalar` fails. -/
@[expose] def deriveKeyPair (G : NominalGroup Elem Scalar WireElem Seed SS) (seed : Seed) :
    Option (NominalGroupKeyPair WireElem Scalar) :=
  (G.randomScalar seed).map fun dk => ⟨G.publicKey dk, dk⟩

/-- Probabilistic nominal-group key generation sampling `dk ← G.sampleScalar`. -/
@[expose] def generateKeyPair (G : NominalGroup Elem Scalar WireElem Seed SS) :
    ProbComp (NominalGroupKeyPair WireElem Scalar) := do
  let dk ← G.sampleScalar
  return ⟨G.publicKey dk, dk⟩

/-- `deriveKeyPair` fails if and only if `randomScalar` fails on `seed`. -/
@[simp, scoped grind =] theorem deriveKeyPair_eq_none_iff
    (G : NominalGroup Elem Scalar WireElem Seed SS) (seed : Seed) :
    G.deriveKeyPair seed = none ↔ G.randomScalar seed = none := by
  simp only [deriveKeyPair, Option.map_eq_none_iff]

/-- Exact characterization of `G.deriveKeyPair seed = some kp`. -/
theorem deriveKeyPair_eq_some_iff (G : NominalGroup Elem Scalar WireElem Seed SS) {seed : Seed}
    {kp : NominalGroupKeyPair WireElem Scalar} :
    G.deriveKeyPair seed = some kp ↔ G.randomScalar seed = some kp.dk ∧ kp.ek = G.publicKey kp.dk :=
  by
  cases kp with
  | mk ek dk =>
    simp only [deriveKeyPair, Option.map_eq_some_iff, NominalGroupKeyPair.mk.injEq]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨dk, hx, rfl, rfl⟩

/-- Any key pair returned by `deriveKeyPair` has `kp.ek = G.publicKey kp.dk`. -/
theorem deriveKeyPair_ek_eq_publicKey (G : NominalGroup Elem Scalar WireElem Seed SS) {seed : Seed}
    {kp : NominalGroupKeyPair WireElem Scalar} (h : G.deriveKeyPair seed = some kp) :
    kp.ek = G.publicKey kp.dk :=
  (G.deriveKeyPair_eq_some_iff.mp h).2

/-- `expToElem` rejects any wire element rejected by `deserializeElement`. -/
@[simp, scoped grind =] theorem expToElem_of_deserialize_none
    (G : NominalGroup Elem Scalar WireElem Seed SS) {p : WireElem}
    (h : G.deserializeElement p = none) (x : Scalar) :
    G.expToElem p x = none := by
  simp only [expToElem, h, Option.map_none]

/-- `exp` rejects any wire element rejected by `deserializeElement`. -/
@[simp, scoped grind =] theorem exp_of_deserialize_none
    (G : NominalGroup Elem Scalar WireElem Seed SS) {p : WireElem}
    (h : G.deserializeElement p = none) (x : Scalar) :
    G.exp p x = none := by
  simp only [exp, expToElem_of_deserialize_none G h x, Option.map_none]

/-- `dhSharedSecret` rejects any wire element rejected by `deserializeElement`. -/
@[simp, scoped grind =] theorem dhSharedSecret_of_deserialize_none
    (G : NominalGroup Elem Scalar WireElem Seed SS) {p : WireElem}
    (h : G.deserializeElement p = none) (x : Scalar) :
    G.dhSharedSecret p x = none := by
  simp only [dhSharedSecret, expToElem_of_deserialize_none G h x, Option.bind_none]

/-- `dhSharedSecret` returns `none` whenever `expToElem` returns a rejected element. -/
theorem dhSharedSecret_of_elementToSharedSecret_none
    (G : NominalGroup Elem Scalar WireElem Seed SS) {p : WireElem} {e : Elem} {x : Scalar}
    (hd : G.deserializeElement p = some e)
    (hs : G.elementToSharedSecret (G.expElem e x) = none) :
    G.dhSharedSecret p x = none := by
  simp only [dhSharedSecret, expToElem, hd, Option.map_some, Option.bind_some, hs]

/-- Exact characterization of `exp p x = some q`. -/
theorem exp_eq_some_iff (G : NominalGroup Elem Scalar WireElem Seed SS) {p q : WireElem}
    {x : Scalar} :
    G.exp p x = some q ↔
      ∃ e, G.deserializeElement p = some e ∧ G.serializeElement (G.expElem e x) = q := by
  simp only [exp, expToElem, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨G.expElem e x, ⟨e, he, rfl⟩, rfl⟩

/-- Exact characterization of `dhSharedSecret p x = some ss`. -/
theorem dhSharedSecret_eq_some_iff (G : NominalGroup Elem Scalar WireElem Seed SS) {p : WireElem}
    {x : Scalar} {ss : SS} :
    G.dhSharedSecret p x = some ss ↔
      ∃ e, G.deserializeElement p = some e ∧ G.elementToSharedSecret (G.expElem e x) = some ss := by
  simp only [dhSharedSecret, expToElem, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hs⟩
    exact ⟨e, he, hs⟩
  · rintro ⟨e, he, hs⟩
    exact ⟨G.expElem e x, ⟨e, he, rfl⟩, hs⟩

/-- Algebraic and serialization well-formedness for a `NominalGroup`
([ConnollyBarnesGrubbs2026], Section 4.2). -/
structure Lawful (G : NominalGroup Elem Scalar WireElem Seed SS) : Prop where
  /-- Deserialization is a left inverse of canonical serialization. -/
  deserialize_serialize : ∀ e, G.deserializeElement (G.serializeElement e) = some e
  /-- Every scalar in the support of `sampleScalar` is valid (in particular, nonzero). -/
  sampleScalar_valid : ∀ x ∈ (ProbComp.eval G.sampleScalar).support, G.validScalar x
  /-- Every scalar returned by `randomScalar` is valid (in particular, nonzero). -/
  randomScalar_valid : ∀ seed x, G.randomScalar seed = some x → G.validScalar x
  /-- Exponentiation commutes across pairs of valid scalars. -/
  expElem_comm : ∀ p x y, G.validScalar x → G.validScalar y →
    G.expElem (G.expElem p x) y = G.expElem (G.expElem p y) x
  /-- `elementToSharedSecret` succeeds on every honest Diffie–Hellman element `Exp(Exp(g, x), y)`
  for valid scalars `x` and `y`. -/
  elementToSharedSecret_dh_isSome : ∀ x y, G.validScalar x → G.validScalar y →
    (G.elementToSharedSecret (G.expElem (G.expElem G.generator x) y)).isSome

namespace Lawful

variable {G : NominalGroup Elem Scalar WireElem Seed SS}

/-- Canonical serialization of valid group elements is injective. -/
theorem serializeElement_injective (hL : G.Lawful) : Function.Injective G.serializeElement := by
  intro e₁ e₂ heq
  have h := congrArg G.deserializeElement heq
  simp only [hL.deserialize_serialize, Option.some.injEq] at h
  exact h

/-- `expToElem` on a serialized element `G.serializeElement e` succeeds and equals `G.expElem e x`.
-/
@[simp, scoped grind =] theorem expToElem_serialize (hL : G.Lawful) (e : Elem) (x : Scalar) :
    G.expToElem (G.serializeElement e) x = some (G.expElem e x) := by
  simp only [expToElem, hL.deserialize_serialize, Option.map_some]

/-- `exp` on a serialized element succeeds and re-serializes `G.expElem e x`. -/
@[simp, scoped grind =] theorem exp_serialize (hL : G.Lawful) (e : Elem) (x : Scalar) :
    G.exp (G.serializeElement e) x = some (G.serializeElement (G.expElem e x)) := by
  simp only [exp, hL.expToElem_serialize, Option.map_some]

/-- `dhSharedSecret` on a serialized element evaluates `elementToSharedSecret (expElem e x)`. -/
@[simp, scoped grind =] theorem dhSharedSecret_serialize (hL : G.Lawful) (e : Elem) (x : Scalar) :
    G.dhSharedSecret (G.serializeElement e) x = G.elementToSharedSecret (G.expElem e x) := by
  simp only [dhSharedSecret, hL.expToElem_serialize, Option.bind_some]

/-- Wire-level Diffie–Hellman exponentiation commutes on valid private scalars. -/
theorem exp_publicKey_comm (hL : G.Lawful) {x y : Scalar} (hx : G.validScalar x)
    (hy : G.validScalar y) :
    G.exp (G.publicKey x) y = G.exp (G.publicKey y) x := by
  have := hL.expElem_comm G.generator x y hx hy
  simp only [publicKey]
  grind

/-- Ephemeral-static Diffie–Hellman shared-secret computation commutes on valid private scalars. -/
theorem dhSharedSecret_publicKey_comm (hL : G.Lawful) {x y : Scalar} (hx : G.validScalar x)
    (hy : G.validScalar y) :
    G.dhSharedSecret (G.publicKey x) y = G.dhSharedSecret (G.publicKey y) x := by
  have := hL.expElem_comm G.generator x y hx hy
  simp only [publicKey]
  grind

/-- Ephemeral-static Diffie–Hellman shared-secret computation succeeds on every pair of valid
private scalars. -/
theorem dhSharedSecret_publicKey_isSome (hL : G.Lawful) {x y : Scalar} (hx : G.validScalar x)
    (hy : G.validScalar y) :
    (G.dhSharedSecret (G.publicKey x) y).isSome := by
  simp only [publicKey, hL.dhSharedSecret_serialize]
  exact hL.elementToSharedSecret_dh_isSome x y hx hy

/-- Every key pair returned by `deriveKeyPair` has a valid scalar and matching `publicKey`. -/
theorem deriveKeyPair_valid (hL : G.Lawful) {seed : Seed}
    {kp : NominalGroupKeyPair WireElem Scalar} (h : G.deriveKeyPair seed = some kp) :
    G.validScalar kp.dk ∧ kp.ek = G.publicKey kp.dk := by
  obtain ⟨hrand, hek⟩ := G.deriveKeyPair_eq_some_iff.mp h
  exact ⟨hL.randomScalar_valid seed kp.dk hrand, hek⟩

/-- Every key pair in the support of `generateKeyPair` has a valid scalar and matching `publicKey`.
-/
theorem mem_support_generateKeyPair (hL : G.Lawful) {kp : NominalGroupKeyPair WireElem Scalar}
    (hkp : kp ∈ (ProbComp.eval G.generateKeyPair).support) :
    G.validScalar kp.dk ∧ kp.ek = G.publicKey kp.dk := by
  supp_cases hkp [generateKeyPair] with ⟨dk, hdk, rfl⟩
  exact ⟨hL.sampleScalar_valid dk hdk, rfl⟩

/-- Construct `NominalGroup.Lawful` for an additive group carrying a `ZMod p` module action
(`expElem e x = x • e`) whose valid scalars are nonzero modulo `p`. -/
theorem of_zmodModule {p : ℕ} {GGrp : Type} [AddCommGroup GGrp] [Module (ZMod p) GGrp]
    {G : NominalGroup GGrp (ZMod p) WireElem Seed SS}
    (hexp : ∀ e x, G.expElem e x = x • e)
    (hds : ∀ e, G.deserializeElement (G.serializeElement e) = some e)
    (hsamp : ∀ x ∈ (ProbComp.eval G.sampleScalar).support, G.validScalar x)
    (hrand : ∀ seed x, G.randomScalar seed = some x → G.validScalar x)
    (hss : ∀ x y, G.validScalar x → G.validScalar y →
      (G.elementToSharedSecret ((y * x) • G.generator)).isSome) :
    G.Lawful where
  deserialize_serialize := hds
  sampleScalar_valid := hsamp
  randomScalar_valid := hrand
  expElem_comm e x y _ _ := by
    simp only [hexp, smul_smul, mul_comm]
  elementToSharedSecret_dh_isSome x y hx hy := by
    simp only [hexp, smul_smul]
    exact hss x y hx hy

end Lawful

/-- Fixed byte-length constants of a byte-serialized nominal group
([ConnollyBarnesGrubbs2026], Section 4.2). -/
structure Sizes where
  /-- Seed length in bytes (`Nseed`, input to `RandomScalar`). -/
  nSeed : ℕ
  /-- Serialized scalar length in bytes (`Nscalar`). -/
  nScalar : ℕ
  /-- Serialized group element length in bytes (`Nelem`). -/
  nElem : ℕ
  /-- Shared secret length in bytes (`Nss`, output of `ElementToSharedSecret`). -/
  nSS : ℕ
  deriving DecidableEq, Repr

/-- Fixed-width byte-length contract for a byte-serialized nominal group
([ConnollyBarnesGrubbs2026], Sections 4.2 and 6.5.2). -/
structure ByteWellFormed {Elem Scalar : Type}
    (G : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)) (sizes : Sizes) : Prop where
  /-- Every serialized group element has length `sizes.nElem`. -/
  length_serializeElement : ∀ e, (G.serializeElement e).length = sizes.nElem
  /-- `deserializeElement` accepts only byte strings of exact length `sizes.nElem`. -/
  length_of_deserializeElement_eq_some :
    ∀ bytes e, G.deserializeElement bytes = some e → bytes.length = sizes.nElem
  /-- `randomScalar` accepts only seeds of exact length `sizes.nSeed`. -/
  length_of_randomScalar_eq_some :
    ∀ seed x, G.randomScalar seed = some x → seed.length = sizes.nSeed
  /-- Every accepted shared secret has length `sizes.nSS`. -/
  length_of_elementToSharedSecret_eq_some :
    ∀ e ss, G.elementToSharedSecret e = some ss → ss.length = sizes.nSS

namespace ByteWellFormed

variable {Elem Scalar : Type} {G : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
variable {sizes : Sizes}

/-- Every nominal-group public key has byte length `sizes.nElem`. -/
theorem length_publicKey (hWF : G.ByteWellFormed sizes) (dk : Scalar) :
    (G.publicKey dk).length = sizes.nElem :=
  hWF.length_serializeElement _

/-- Every accepted wire exponentiation output has byte length `sizes.nElem`. -/
theorem length_of_exp_eq_some (hWF : G.ByteWellFormed sizes) {p q : List Byte} {x : Scalar}
    (h : G.exp p x = some q) : q.length = sizes.nElem := by
  obtain ⟨e, _, rfl⟩ := (G.exp_eq_some_iff).mp h
  exact hWF.length_serializeElement _

/-- Every accepted Diffie–Hellman shared secret has byte length `sizes.nSS`. -/
theorem length_of_dhSharedSecret_eq_some (hWF : G.ByteWellFormed sizes) {p ss : List Byte}
    {x : Scalar} (h : G.dhSharedSecret p x = some ss) : ss.length = sizes.nSS := by
  obtain ⟨e, _, hs⟩ := (G.dhSharedSecret_eq_some_iff).mp h
  exact hWF.length_of_elementToSharedSecret_eq_some _ _ hs

/-- `deserializeElement` rejects any byte string whose length differs from `sizes.nElem`. -/
theorem deserializeElement_of_length_ne (hWF : G.ByteWellFormed sizes) {bytes : List Byte}
    (hne : bytes.length ≠ sizes.nElem) : G.deserializeElement bytes = none := by
  cases hd : G.deserializeElement bytes with
  | none => rfl
  | some e => exact absurd (hWF.length_of_deserializeElement_eq_some bytes e hd) hne

end ByteWellFormed

end NominalGroup

/-! ### Non-Vacuity and Boundary Witnesses -/

section NonVacuity

private def zmod7Sizes : NominalGroup.Sizes :=
  ⟨2, 1, 1, 1⟩

private def zmod7RejectSample : List Byte → Option (ZMod 7)
  | [b₁, b₂] =>
    if 0 < b₁.val ∧ b₁.val < 7 then some (b₁.val : ZMod 7)
    else if 0 < b₂.val ∧ b₂.val < 7 then some (b₂.val : ZMod 7)
    else none
  | _ => none

private def zmod7Group : NominalGroup (ZMod 7) (ZMod 7) (List Byte) (List Byte) (List Byte) where
  generator := 1
  serializeElement e := [⟨e.val, by have := e.val_lt; omega⟩]
  deserializeElement
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  expElem e x := x * e
  randomScalar := zmod7RejectSample
  sampleScalar := pure 3
  elementToSharedSecret e := if e = 0 then none else some [⟨e.val, by have := e.val_lt; omega⟩]
  validScalar x := x ≠ 0

private theorem zmod7Group_lawful : zmod7Group.Lawful := by
  refine NominalGroup.Lawful.of_zmodModule (p := 7) (fun _ _ => rfl)
    (fun e => by simp only [zmod7Group, ZMod.val_lt, ↓reduceIte, ZMod.natCast_zmod_val])
    (fun x hx => by
      supp_cases hx [zmod7Group]
      change (3 : ZMod 7) ≠ 0
      decide)
    (fun seed x hx => by
      match seed with
      | [b₁, b₂] =>
        simp only [zmod7Group, zmod7RejectSample] at hx
        split_ifs at hx with h₁ h₂
        · cases hx
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt h₁.2, ZMod.val_zero] at hv
          omega
        · cases hx
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt h₂.2, ZMod.val_zero] at hv
          omega
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp only [zmod7Group, zmod7RejectSample, reduceCtorEq] at hx)
    (fun x y hx hy => by
      dsimp only [zmod7Group] at hx hy
      have hne : y * x ≠ 0 := by
        revert x y hx hy
        decide
      simp only [zmod7Group, smul_eq_mul, mul_one, hne, ↓reduceIte, Option.isSome_some])

private theorem zmod7Group_byteWellFormed : zmod7Group.ByteWellFormed zmod7Sizes where
  length_serializeElement _ := rfl
  length_of_deserializeElement_eq_some bytes e h := by
    match bytes with
    | [_] => rfl
    | [] | _ :: _ :: _ => simp only [zmod7Group, reduceCtorEq] at h
  length_of_randomScalar_eq_some seed x h := by
    match seed with
    | [_, _] => rfl
    | [] | [_] | _ :: _ :: _ :: _ => simp only [zmod7Group, zmod7RejectSample, reduceCtorEq] at h
  length_of_elementToSharedSecret_eq_some e ss h := by
    simp only [zmod7Group] at h
    split_ifs at h
    cases h
    rfl

private example :
    -- Byte-length well-formedness holds for `zmod7Group`
    zmod7Group.ByteWellFormed zmod7Sizes ∧
    -- Valid DH exchange succeeds and commutes
    zmod7Group.dhSharedSecret (zmod7Group.publicKey 3) 5 =
      zmod7Group.dhSharedSecret (zmod7Group.publicKey 5) 3 ∧
    -- Invalid wire encoding (>= 7 or wrong length) fails `exp` and `dhSharedSecret`
    zmod7Group.exp [⟨7, by decide⟩] 3 = none ∧
    zmod7Group.dhSharedSecret [⟨1, by decide⟩, ⟨2, by decide⟩] 3 = none ∧
    -- Valid wire element `0` is rejected by `elementToSharedSecret` (modeling X25519 all-zero)
    zmod7Group.dhSharedSecret [⟨0, by decide⟩] 3 = none ∧
    -- Rejection sampling falls back to second byte on `0` and fails on exhausted `[0, 0]`
    zmod7Group.randomScalar [⟨0, by decide⟩, ⟨4, by decide⟩] = some 4 ∧
    zmod7Group.randomScalar [⟨0, by decide⟩, ⟨0, by decide⟩] = none :=
  ⟨zmod7Group_byteWellFormed,
   zmod7Group_lawful.dhSharedSecret_publicKey_comm (by change (3 : ZMod 7) ≠ 0; decide)
     (by change (5 : ZMod 7) ≠ 0; decide),
   rfl, rfl, rfl, rfl, rfl⟩

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
