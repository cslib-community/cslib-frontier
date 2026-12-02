/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Finset.Powerset
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset

/-!
# Diffie–Hellman Private Set Intersection (`DH-PSI`)

This module formalizes the commutative Diffie–Hellman private set intersection protocol of
Meadows (1986) and Huberman–Franklin–Hogg (1999) over a finite commutative group written additively
as a `ZMod q`-module `G`, matching `CslibFrontier/Crypto/Protocols/OPRF/DiffieHellman.lean`.
Textbook exponentiation `H(x)^α` is written `α • H x` for units `α : (ZMod q)ˣ`.

## Protocol overview

For client input set `A : Finset X`, server input set `B : Finset X`, hash function `H : X → G`,
client blinding key `α : (ZMod q)ˣ`, and server blinding key `β : (ZMod q)ˣ`:

1. **Client Round 1 (`clientRound1`):** the client hashes and blinds its set, sending
   `msg₁ = blindSet α (A.image H) = {α • H x | x ∈ A}`.
2. **Server Round 2 (`serverRound2`):** the server returns `doubleBlind β msg₁` (pairing each
   `u ∈ msg₁` with `β • u`) together with
   `serverBlinded = clientRound1 H β B = {β • H y | y ∈ B}`.
3. **2-message client output (`clientOutput`):** the client blinds `resp.serverBlinded` by `α`,
   matches each `x ∈ A` via `resp.echoed`, and recovers
   `{x ∈ A | (α * β) • H x ∈ {(β * α) • H y | y ∈ B}}`.
4. **3-message symmetric variant (`serverOutput`):** sending `doubleBlind α resp.serverBlinded` back
   lets the server recover `A ∩ B` symmetrically (`serverOutput_eq_inter`).

## Scope

* **Model and group notation:** All algebraic correctness and single-item/idealized `PMF` privacy
  laws work over an arbitrary `AddCommGroup G` with `Module (ZMod q) G`; no primality or finiteness
  is needed for correctness (`clientOutput_eq_inter`, `serverOutput_eq_inter`), while single-element
  nonzero uniformity (`map_units_smul_eq_uniformOfFinset`, `map_clientRound1_singleton`) uses
  `[Fact q.Prime]` and `Fintype.card G = q`.
* **Computational vs. idealized privacy:** Against a polynomial-time adversary with fixed public
  `H`, hiding the unmatched sets relies on DDH / One-More-Gap-DH assumptions not formalized here.
  Instead, we prove exact `PMF` distribution laws in the random-oracle (`H` uniform on `X → G` or
  `X ↪ G`) and idealized independent-blinding (`idealServerRound2`) models showing that the
  Round 1 message alone (without oracle access to `H`) depends only on `A.card`, and the
  semi-honest client transcript (fixed `α`, `β`; oracle restricted to `A`; honest Round 1;
  `Finset` abstracting wire order) depends only on `A ∩ B` and `B.card`.
* **References:** C. Meadows, *A More Efficient Cryptographic Matchmaking Protocol for Use in the
  Absence of a Continuously Available Third Party*, IEEE Symposium on Security and Privacy (1986);
  B. A. Huberman, M. Franklin, and T. Hogg, *Enhancing Privacy and Trust in Electronic Communities*,
  ACM Conference on Electronic Commerce (1999).

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.DoubleBlindedPair`, `Cslib.Crypto.Protocols.DHPSI.ServerResponse`,
  `Cslib.Crypto.Protocols.DHPSI.ClientTranscript`: typed protocol records.
* `Cslib.Crypto.Protocols.DHPSI.blindSet`, `Cslib.Crypto.Protocols.DHPSI.doubleBlind`: single- and
  paired-element blinding operations on finite sets of group elements.
* `Cslib.Crypto.Protocols.DHPSI.clientRound1`, `Cslib.Crypto.Protocols.DHPSI.serverRound2`,
  `Cslib.Crypto.Protocols.DHPSI.finalizeIntersection`, `Cslib.Crypto.Protocols.DHPSI.clientOutput`,
  `Cslib.Crypto.Protocols.DHPSI.serverOutput`: 2-message and 3-message `DH-PSI` execution.
* `Cslib.Crypto.Protocols.DHPSI.idealServerRound2`, `Cslib.Crypto.Protocols.DHPSI.clientView`,
  `Cslib.Crypto.Protocols.DHPSI.simClientView`: idealized independent-blinding and random-oracle
  view/simulator definitions.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.blindSet_comm`, `Cslib.Crypto.Protocols.DHPSI.blindSet_inv`: exact
  commutativity and invertibility of unit blinding.
* `Cslib.Crypto.Protocols.DHPSI.clientOutput_eq_filter`,
  `Cslib.Crypto.Protocols.DHPSI.clientOutput_eq_inter`,
  `Cslib.Crypto.Protocols.DHPSI.card_clientOutput`,
  `Cslib.Crypto.Protocols.DHPSI.clientOutput_comm`,
  `Cslib.Crypto.Protocols.DHPSI.serverOutput_eq_inter`: exact 2-message and 3-message intersection
  correctness, cardinality, and symmetry when `H` has no collisions across `A` and `B`.
* `Cslib.Crypto.Protocols.DHPSI.map_units_smul_eq_uniformOfFinset`,
  `Cslib.Crypto.Protocols.DHPSI.map_clientRound1_singleton`: exact uniformity over `G \ {0}` for
  single nonzero inputs under uniform `α : (ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.DHPSI.map_clientRound1_uniform`,
  `Cslib.Crypto.Protocols.DHPSI.map_clientRound1_embedding`: under uniform random-oracle `H`, the
  Round 1 message alone (without oracle access to `H`) depends only on `A.card` (and is uniform on
  `powersetCard A.card` when `H` is a uniform embedding `X ↪ G`).
* `Cslib.Crypto.Protocols.DHPSI.map_clientView_uniform`,
  `Cslib.Crypto.Protocols.DHPSI.map_clientView_embedding_eq_of_inter_eq_card_eq`,
  `Cslib.Crypto.Protocols.DHPSI.map_idealServerRound2_eq_of_inter_eq_card_eq`: semi-honest client
  transcript (fixed `α`, `β`; oracle restricted to `A`; honest Round 1) factorization and exact
  distribution invariance under replacing unmatched items `B \ A` preserving `A ∩ B` and `B.card`.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability
open scoped ENNReal

/-! ### Protocol messages and transcript records -/

/-- A client-supplied blinded element `input = u` paired with the peer's double-blinded response
`output = β • u`, preserving lookup correspondence over unordered finite sets. -/
@[ext]
structure DoubleBlindedPair (G : Type) where
  /-- The single-blinded element supplied in Round 1 (or server's message in Round 2). -/
  input : G
  /-- The double-blinded element returned by the peer. -/
  output : G

instance {G : Type} [DecidableEq G] : DecidableEq (DoubleBlindedPair G) :=
  fun p₁ p₂ => decidable_of_iff (p₁.input = p₂.input ∧ p₁.output = p₂.output) (by
    constructor
    · rintro ⟨h₁, h₂⟩
      exact DoubleBlindedPair.ext h₁ h₂
    · intro h
      subst h
      exact ⟨rfl, rfl⟩)

/-- Server's Round 2 message in `DH-PSI`: double-blinded echoes of the client's Round 1 set paired
with the server's own single-blinded elements. -/
@[ext]
structure ServerResponse (G : Type) where
  /-- Echoed `(u, β • u)` pairs for every `u` sent in Round 1. -/
  echoed : Finset (DoubleBlindedPair G)
  /-- Server's single-blinded set `{β • H y | y ∈ B}`. -/
  serverBlinded : Finset G

instance {G : Type} [DecidableEq G] : DecidableEq (ServerResponse G) :=
  fun r₁ r₂ => decidable_of_iff
    (r₁.echoed = r₂.echoed ∧ r₁.serverBlinded = r₂.serverBlinded) (by
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ServerResponse.ext h₁ h₂
      · intro h
        subst h
        exact ⟨rfl, rfl⟩)

/-- Semi-honest client transcript given its input set `A` (oracle restricted to `A`, fixed `α`,
`β`, honest Round 1): `H x` on `x ∈ A` together with the server's Round 2 response. -/
@[ext]
structure ClientTranscript {X : Type*} (A : Finset X) (G : Type) where
  /-- Hash values of the client's elements `A`. -/
  hashOnClient : A → G
  /-- The server's Round 2 response. -/
  response : ServerResponse G

/-! ### Protocol operations -/

section Protocol

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} [Module (ZMod q) G]

/-- Blind every group element in `S` by the invertible exponent `α : (ZMod q)ˣ`. -/
@[expose] def blindSet (α : (ZMod q)ˣ) (S : Finset G) : Finset G :=
  S.image fun g => α • g

/-- Pair each received group element `u ∈ S` with its double-blinded image `β • u`. -/
@[expose] def doubleBlind (β : (ZMod q)ˣ) (S : Finset G) : Finset (DoubleBlindedPair G) :=
  S.image fun u => { input := u, output := β • u }

/-- Client's Round 1 message: `{α • H x | x ∈ A}`. -/
@[expose] def clientRound1 {X : Type*} (H : X → G) (α : (ZMod q)ˣ) (A : Finset X) : Finset G :=
  blindSet α (A.image H)

/-- Server's Round 2 message: echo `(u, β • u)` for `u ∈ msg₁` alongside `{β • H y | y ∈ B}`. -/
@[expose] def serverRound2 {X : Type*} (H : X → G) (β : (ZMod q)ˣ) (msg₁ : Finset G)
    (B : Finset X) : ServerResponse G :=
  { echoed := doubleBlind β msg₁, serverBlinded := clientRound1 H β B }

/-- Shared final intersection step: keep elements `x ∈ S` whose blinded image `e • H x` appears in
`echoed` paired with an output belonging to `blindSet e peerBlinded`. -/
@[expose] def finalizeIntersection {X : Type*} (H : X → G) (e : (ZMod q)ˣ) (S : Finset X)
    (peerBlinded : Finset G) (echoed : Finset (DoubleBlindedPair G)) : Finset X :=
  S.filter fun x => ∃ p ∈ echoed, p.input = e • H x ∧ p.output ∈ blindSet e peerBlinded

/-- 2-message client output of `DH-PSI` for inputs `A`, `B` and unit keys `α`, `β`. -/
@[expose] def clientOutput {X : Type*} (H : X → G) (α β : (ZMod q)ˣ)
    (A B : Finset X) : Finset X :=
  finalizeIntersection H α A
    (serverRound2 H β (clientRound1 H α A) B).serverBlinded
    (serverRound2 H β (clientRound1 H α A) B).echoed

/-- 3-message server output when the client returns `doubleBlind α resp.serverBlinded`. -/
@[expose] def serverOutput {X : Type*} (H : X → G) (α β : (ZMod q)ˣ)
    (A B : Finset X) : Finset X :=
  finalizeIntersection H β B (clientRound1 H α A)
    (doubleBlind α (serverRound2 H β (clientRound1 H α A) B).serverBlinded)

/-- Idealized independent-blinding Round 2 response: uses the real `H` on `A ∩ B` (and on `A` for
echoes) and an independent table `r : X → G` on the unmatched server items `B \ A`. -/
@[expose] def idealServerRound2 {X : Type*} [DecidableEq X] (H r : X → G) (α β : (ZMod q)ˣ)
    (A B : Finset X) : ServerResponse G :=
  { echoed := doubleBlind β (clientRound1 H α A)
    serverBlinded := blindSet β ((A ∩ B).image H) ∪ blindSet β ((B \ A).image r) }

/-- Semi-honest client transcript (fixed `α`, `β`; oracle restricted to `A`; honest Round 1) in
the random-oracle model for `H : X → G`. -/
@[expose] def clientView {X : Type*} (H : X → G) (α β : (ZMod q)ˣ)
    (A B : Finset X) : ClientTranscript A G :=
  { hashOnClient := A.restrict H
    response := serverRound2 H β (clientRound1 H α A) B }

/-- Idealized simulator for the semi-honest client transcript given only `hA : A → G`, the
intersection `I`, and `k` fresh group elements `r : Fin k → G` for unmatched items. -/
@[expose] def simClientView {X : Type*} [DecidableEq X] (A I : Finset X) (k : ℕ) (α β : (ZMod q)ˣ)
    (hA : A → G) (r : Fin k → G) : ClientTranscript A G :=
  { hashOnClient := hA
    response :=
      { echoed := doubleBlind β (blindSet α (Finset.univ.image hA))
        serverBlinded :=
          blindSet β ((A.attach.filter fun x => x.val ∈ I).image hA) ∪ Finset.univ.image r } }

end Protocol

/-! ### Algebraic laws and protocol correctness -/

section Algebra

variable {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ} [Module (ZMod q) G]

omit [DecidableEq G] in
private theorem smul_unit_injective (α : (ZMod q)ˣ) : Function.Injective (fun g : G => α • g) :=
  fun _ _ h => by simpa only [inv_smul_smul] using congrArg (α⁻¹ • ·) h

@[simp]
theorem mem_blindSet_iff (α : (ZMod q)ˣ) (S : Finset G) (g : G) :
    α • g ∈ blindSet α S ↔ g ∈ S := by
  simp only [blindSet, Finset.mem_image]
  exact ⟨fun ⟨g', hg', heq⟩ => smul_unit_injective α heq ▸ hg', fun hg => ⟨g, hg, rfl⟩⟩

@[simp]
theorem blindSet_blindSet (α β : (ZMod q)ˣ) (S : Finset G) :
    blindSet α (blindSet β S) = blindSet (α * β) S := by
  ext g
  simp only [blindSet, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, mul_smul α β x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨β • x, ⟨x, hx, rfl⟩, (mul_smul α β x).symm⟩

/-- Blinding by two units `α, β : (ZMod q)ˣ` commutes on every finite set `S : Finset G`. -/
theorem blindSet_comm (α β : (ZMod q)ˣ) (S : Finset G) :
    blindSet α (blindSet β S) = blindSet β (blindSet α S) := by
  rw [blindSet_blindSet, blindSet_blindSet, mul_comm]

/-- Unblinding by `α⁻¹` recovers `S` for any unit `α : (ZMod q)ˣ`. -/
theorem blindSet_inv (α : (ZMod q)ˣ) (S : Finset G) :
    blindSet α⁻¹ (blindSet α S) = S := by
  rw [blindSet_blindSet, inv_mul_cancel]
  ext g
  simp [blindSet, one_smul]

/-- Blinding by a unit preserves set cardinality. -/
theorem card_blindSet (α : (ZMod q)ˣ) (S : Finset G) :
    (blindSet α S).card = S.card :=
  Finset.card_image_of_injective S (smul_unit_injective α)

@[simp]
theorem blindSet_union (α : (ZMod q)ˣ) (S T : Finset G) :
    blindSet α (S ∪ T) = blindSet α S ∪ blindSet α T :=
  Finset.image_union _ _

section Sets

variable {X : Type*}

/-- Core equivalence reducing `finalizeIntersection` against `doubleBlind` to double-blinded set
membership. -/
theorem finalizeIntersection_doubleBlind (H : X → G) (e₁ e₂ : (ZMod q)ˣ) (S P : Finset X) :
    finalizeIntersection H e₁ S (blindSet e₂ (P.image H))
        (doubleBlind e₂ (blindSet e₁ (S.image H))) =
      S.filter fun x => (e₁ * e₂) • H x ∈ blindSet (e₂ * e₁) (P.image H) := by
  ext x
  simp only [finalizeIntersection]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [doubleBlind, blindSet, Finset.mem_image]
  constructor
  · rintro ⟨hx, p, ⟨u, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩, hin, _, ⟨_, ⟨y, hyP, rfl⟩, rfl⟩, hsmul⟩
    refine ⟨hx, H y, ⟨y, hyP, rfl⟩, ?_⟩
    dsimp only at hin hsmul
    rw [mul_comm e₂ e₁, mul_smul, hsmul, hin, ← mul_smul, mul_comm e₂ e₁]
  · rintro ⟨hx, _, ⟨y, hyP, rfl⟩, hmem⟩
    refine ⟨hx, ⟨e₁ • H x, e₂ • (e₁ • H x)⟩,
      ⟨e₁ • H x, ⟨H x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl, e₂ • H y, ⟨H y, ⟨y, hyP, rfl⟩, rfl⟩, ?_⟩
    rw [← mul_smul, mul_comm e₁ e₂, hmem, mul_comm e₁ e₂, mul_smul]

/-- Closed-form characterization of `clientOutput H α β A B` matching
`{x ∈ A | (α * β) • H x ∈ {(β * α) • H y | y ∈ B}}`. -/
theorem clientOutput_eq_filter (H : X → G) (α β : (ZMod q)ˣ) (A B : Finset X) :
    clientOutput H α β A B =
      A.filter fun x => (α * β) • H x ∈ blindSet (β * α) (B.image H) := by
  simpa only [clientOutput, serverRound2, clientRound1] using
    finalizeIntersection_doubleBlind H α β A B

/-- Exact 2-message `DH-PSI` correctness: whenever `H` has no collisions between `A` and `B` (in
particular whenever `H` is injective on `A ∪ B`), `clientOutput H α β A B = A ∩ B`. -/
theorem clientOutput_eq_inter [DecidableEq X] (H : X → G) (α β : (ZMod q)ˣ) {A B : Finset X}
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    clientOutput H α β A B = A ∩ B := by
  rw [clientOutput_eq_filter]
  ext x
  rw [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hxA, hmem⟩
    rw [mul_comm β α, mem_blindSet_iff, Finset.mem_image] at hmem
    obtain ⟨y, hyB, hyx⟩ := hmem
    exact ⟨hxA, (hH x hxA y hyB hyx.symm) ▸ hyB⟩
  · rintro ⟨hxA, hxB⟩
    refine ⟨hxA, ?_⟩
    rw [mul_comm β α, mem_blindSet_iff]
    exact Finset.mem_image_of_mem H hxB

/-- Exact output cardinality for 2-message `DH-PSI`. -/
theorem card_clientOutput [DecidableEq X] (H : X → G) (α β : (ZMod q)ˣ) {A B : Finset X}
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    (clientOutput H α β A B).card = (A ∩ B).card := by
  rw [clientOutput_eq_inter H α β hH]

/-- Symmetry of `clientOutput` in party order and keys under collision-free `H`. -/
theorem clientOutput_comm (H : X → G) (α β : (ZMod q)ˣ) {A B : Finset X}
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    clientOutput H α β A B = clientOutput H β α B A := by
  classical
  rw [clientOutput_eq_inter H α β hH,
    clientOutput_eq_inter H β α (fun y hy x hx heq => (hH x hx y hy heq.symm).symm),
    Finset.inter_comm]

/-- Exact 3-message `DH-PSI` correctness for the server: when the client returns
`doubleBlind α resp.serverBlinded`, `serverOutput H α β A B = A ∩ B`. -/
theorem serverOutput_eq_inter [DecidableEq X] (H : X → G) (α β : (ZMod q)ˣ) {A B : Finset X}
    (hH : ∀ x ∈ A, ∀ y ∈ B, H x = H y → x = y) :
    serverOutput H α β A B = A ∩ B := by
  have h1 : serverOutput H α β A B =
      B.filter fun y => (β * α) • H y ∈ blindSet (α * β) (A.image H) := by
    simpa only [serverOutput, serverRound2, clientRound1] using
      finalizeIntersection_doubleBlind H β α B A
  rw [h1]
  ext y
  rw [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hyB, hmem⟩
    rw [mul_comm α β, mem_blindSet_iff, Finset.mem_image] at hmem
    obtain ⟨x, hxA, hxy⟩ := hmem
    exact ⟨(hH x hxA y hyB hxy) ▸ hxA, hyB⟩
  · rintro ⟨hyA, hyB⟩
    refine ⟨hyB, ?_⟩
    rw [mul_comm α β, mem_blindSet_iff]
    exact Finset.mem_image_of_mem H hyA

/-- Setting `r = H` in `idealServerRound2` recovers the real `serverRound2` response. -/
theorem idealServerRound2_self [DecidableEq X] (H : X → G) (α β : (ZMod q)ˣ) (A B : Finset X) :
    idealServerRound2 H H α β A B = serverRound2 H β (clientRound1 H α A) B := by
  have hsplit : (A ∩ B) ∪ (B \ A) = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ A <;> simp [hx]
  ext <;> simp only [idealServerRound2, serverRound2, clientRound1, ← blindSet_union,
    ← Finset.image_union, hsplit]

end Sets

end Algebra

/-! ### Ideal-blinding and random-oracle privacy laws -/

section Privacy

private theorem exists_perm_image_eq {α : Type*} [Finite α] [DecidableEq α]
    {S₁ S₂ : Finset α} (hcard : S₁.card = S₂.card) :
    ∃ π : Equiv.Perm α, S₁.image π = S₂ := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsub : Fintype.card {a : α // a ∈ S₁} = Fintype.card {a : α // a ∈ S₂} := by
    simpa only [Fintype.card_coe] using hcard
  have hcompl : Fintype.card {a : α // a ∉ S₁} = Fintype.card {a : α // a ∉ S₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
  let e₁ := Fintype.equivOfCardEq hsub
  let e₂ := Fintype.equivOfCardEq hcompl
  let π : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨π, ?_⟩
  ext b
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hsymm : (Equiv.sumCompl (· ∈ S₁)).symm a = Sum.inl ⟨a, ha⟩ :=
      (Equiv.sumCompl (· ∈ S₁)).symm_apply_eq.mpr rfl
    simp only [π, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl]
    exact (e₁ ⟨a, ha⟩).property
  · intro hb
    refine ⟨(e₁.symm ⟨b, hb⟩).val, (e₁.symm ⟨b, hb⟩).property, ?_⟩
    have hsymm : (Equiv.sumCompl (· ∈ S₁)).symm (e₁.symm ⟨b, hb⟩).val =
        Sum.inl (e₁.symm ⟨b, hb⟩) :=
      (Equiv.sumCompl (· ∈ S₁)).symm_apply_eq.mpr rfl
    simp [π, hsymm]

private theorem card_filter_notMem_eq_card_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) :
    (Finset.univ.filter fun x : {x : α // x ∉ A} => x.val ∈ B).card = (B \ A).card := by
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_sdiff.mpr ⟨hx, x.property⟩
  · obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
    exact ⟨⟨y, hyA⟩, by simp [hyB], rfl⟩

private theorem card_subtype_notMem_eq_card_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (B.subtype (· ∉ A)).card = (B \ A).card := by
  refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ?_)
  · simp only [Finset.mem_subtype] at hx
    exact Finset.mem_sdiff.mpr ⟨hx, x.property⟩
  · obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
    exact ⟨⟨y, hyA⟩, Finset.mem_subtype.mpr hyB, rfl⟩

private theorem exists_perm_fixing_image_eq {α : Type*} [Finite α] [DecidableEq α]
    {A B₁ B₂ : Finset α} (hinter : A ∩ B₁ = A ∩ B₂) (hcard : B₁.card = B₂.card) :
    ∃ π : Equiv.Perm α, (∀ a ∈ A, π a = a) ∧ B₁.image π = B₂ := by
  let S₁ : Finset {x : α // x ∉ A} := B₁.subtype (· ∉ A)
  let S₂ : Finset {x : α // x ∉ A} := B₂.subtype (· ∉ A)
  have hsdiff : (B₁ \ A).card = (B₂ \ A).card := by
    have h₁ := Finset.card_sdiff_add_card_inter B₁ A
    have h₂ := Finset.card_sdiff_add_card_inter B₂ A
    rw [Finset.inter_comm B₁ A, hinter] at h₁
    rw [Finset.inter_comm B₂ A, ← hcard] at h₂
    omega
  obtain ⟨π', hπ'⟩ := exists_perm_image_eq
    ((card_subtype_notMem_eq_card_sdiff A B₁).trans
      (hsdiff.trans (card_subtype_notMem_eq_card_sdiff A B₂).symm))
  let π : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ A)).symm.trans
      ((Equiv.sumCongr (Equiv.refl _) π').trans (Equiv.sumCompl (· ∈ A)))
  have hsymm_mem (a : α) (ha : a ∈ A) :
      (Equiv.sumCompl (· ∈ A)).symm a = Sum.inl ⟨a, ha⟩ :=
    (Equiv.sumCompl (· ∈ A)).symm_apply_eq.mpr rfl
  have hsymm_not (a : α) (ha : a ∉ A) :
      (Equiv.sumCompl (· ∈ A)).symm a = Sum.inr ⟨a, ha⟩ :=
    (Equiv.sumCompl (· ∈ A)).symm_apply_eq.mpr rfl
  refine ⟨π, fun a ha => ?_, ?_⟩
  · simp [π, hsymm_mem a ha]
  · ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, haB₁, rfl⟩
      by_cases haA : a ∈ A
      · have hfix : π a = a := by simp [π, hsymm_mem a haA]
        rw [hfix]
        have ha_int : a ∈ A ∩ B₂ := hinter ▸ Finset.mem_inter.mpr ⟨haA, haB₁⟩
        exact (Finset.mem_inter.mp ha_int).right
      · have hm : π' ⟨a, haA⟩ ∈ S₂ := by
          dsimp only [S₂]
          rw [← hπ']
          exact Finset.mem_image_of_mem π' (Finset.mem_subtype.mpr haB₁)
        simp only [S₂, Finset.mem_subtype] at hm
        simpa [π, hsymm_not a haA] using hm
    · intro hbB₂
      by_cases hbA : b ∈ A
      · have hb_int : b ∈ A ∩ B₁ := hinter.symm ▸ Finset.mem_inter.mpr ⟨hbA, hbB₂⟩
        refine ⟨b, (Finset.mem_inter.mp hb_int).right, ?_⟩
        simp [π, hsymm_mem b hbA]
      · have hm : ⟨b, hbA⟩ ∈ S₁.image π' := by
          rw [hπ']
          exact Finset.mem_subtype.mpr hbB₂
        obtain ⟨⟨a, haA⟩, haS₁, haeq⟩ := Finset.mem_image.mp hm
        simp only [S₁, Finset.mem_subtype] at haS₁
        refine ⟨a, haS₁, ?_⟩
        simp [π, hsymm_not a haA, haeq]

section PrimeOrderUnit

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {q : ℕ} [Fact q.Prime] [Module (ZMod q) G]

/-- In a group `G` of prime order `q`, blinding any nonzero element `h ≠ 0` by a uniform unit
`α : (ZMod q)ˣ` gives the uniform distribution on `G \ {0}`. -/
theorem map_units_smul_eq_uniformOfFinset (hq : Fintype.card G = q) {h : G} (hh : h ≠ 0) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).map fun α => α • h) =
      PMF.uniformOfFinset ((Finset.univ : Finset G).erase 0)
        ⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩ := by
  let _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let f : ZMod q → G := fun c => c • h
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    dsimp only [f] at heq
    have hsub : (c₁ - c₂) • h = 0 := by rw [sub_smul, heq, sub_self]
    by_contra hne
    have hc : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have h0 : h = 0 := by
      simpa only [inv_smul_smul₀ hc, smul_zero] using congrArg ((c₁ - c₂)⁻¹ • ·) hsub
    exact hh h0
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [ZMod.card, hq]⟩
  let S : Finset G := (Finset.univ : Finset G).erase 0
  let _ : Nonempty S := ⟨⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩⟩
  let mapUnit : (ZMod q)ˣ → S := fun α =>
    ⟨α • h, Finset.mem_erase.mpr
      ⟨fun h0 => hh (by simpa only [inv_smul_smul, smul_zero] using congrArg (α⁻¹ • ·) h0),
       Finset.mem_univ _⟩⟩
  have hbijU : Function.Bijective mapUnit := by
    refine ⟨fun α₁ α₂ heq => Units.ext (hinj (congrArg Subtype.val heq)), fun ⟨y, hy⟩ => ?_⟩
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).left
    obtain ⟨c, rfl⟩ := hbij.surjective y
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hy0 (zero_smul _ _)
    exact ⟨Units.mk0 c hc0, rfl⟩
  let e : (ZMod q)ˣ ≃ S := Equiv.ofBijective mapUnit hbijU
  calc ((PMF.uniformOfFintype (ZMod q)ˣ).map fun α => α • h)
      = ((PMF.uniformOfFintype (ZMod q)ˣ).map e).map Subtype.val := by
          rw [PMF.map_comp]
          rfl
    _ = (PMF.uniformOfFintype S).map Subtype.val := by
          rw [PMF.uniformOfFintype_map_equiv e]
    _ = PMF.uniformOfFinset S ⟨h, Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩⟩ :=
          PMF.uniformOfFintype_finset_map_val S

/-- A single-element Round 1 message `{α • H x}` alone (for any `H x ≠ 0` and uniform
`α : (ZMod q)ˣ`) is distributed as `{g}` for uniform `g ∈ G \ {0}`, independent of `x`. -/
theorem map_clientRound1_singleton {X : Type*} (hq : Fintype.card G = q)
    (H : X → G) {x : X} (hx : H x ≠ 0) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).map fun α => clientRound1 H α {x}) =
      (PMF.uniformOfFinset ((Finset.univ : Finset G).erase 0)
        ⟨H x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ (H x)⟩⟩).map fun g => ({g} : Finset G) := by
  have hcomp : (fun α : (ZMod q)ˣ => clientRound1 H α {x}) =
      (fun g : G => ({g} : Finset G)) ∘ (fun α : (ZMod q)ˣ => α • H x) := by
    funext α
    simp [clientRound1, blindSet]
  rw [hcomp, ← PMF.map_comp, map_units_smul_eq_uniformOfFinset hq hx]

end PrimeOrderUnit

section RandomOracleAndIdeal

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {q : ℕ} [Module (ZMod q) G] {X : Type*} [Fintype X] [DecidableEq X]

private def scaleFunEquiv (α : (ZMod q)ˣ) : (X → G) ≃ (X → G) where
  toFun H x := α • H x
  invFun H x := α⁻¹ • H x
  left_inv H := funext fun x => inv_smul_smul α (H x)
  right_inv H := funext fun x => smul_inv_smul α (H x)

private def scaleEmbEquiv (α : (ZMod q)ˣ) : (X ↪ G) ≃ (X ↪ G) where
  toFun H := ⟨fun x => α • H x, fun _ _ h => H.injective (smul_unit_injective α h)⟩
  invFun H := ⟨fun x => α⁻¹ • H x, fun _ _ h => H.injective (smul_unit_injective α⁻¹ h)⟩
  left_inv H := Function.Embedding.ext fun x => inv_smul_smul α (H x)
  right_inv H := Function.Embedding.ext fun x => smul_inv_smul α (H x)

private def permPostEmbEquiv (π : Equiv.Perm G) : (X ↪ G) ≃ (X ↪ G) where
  toFun H := H.trans π.toEmbedding
  invFun H := H.trans π.symm.toEmbedding
  left_inv H := Function.Embedding.ext fun x => π.symm_apply_apply (H x)
  right_inv H := Function.Embedding.ext fun x => π.apply_symm_apply (H x)

private def permPreEmbEquiv (π : Equiv.Perm X) : (X ↪ G) ≃ (X ↪ G) where
  toFun H := π.toEmbedding.trans H
  invFun H := π.symm.toEmbedding.trans H
  left_inv H := Function.Embedding.ext fun x => congrArg H (π.apply_symm_apply x)
  right_inv H := Function.Embedding.ext fun x => congrArg H (π.symm_apply_apply x)

/-- Under a uniform random oracle `H : X → G`, the Round 1 message `clientRound1 H α A` has the
same distribution as the image of `A.card` independent uniform group elements, depending only on
`A.card` and hiding both `A` and `α`. -/
theorem map_clientRound1_uniform (α : (ZMod q)ˣ) (A : Finset X) :
    ((PMF.uniformOfFintype (X → G)).map fun H => clientRound1 H α A) =
      (PMF.uniformOfFintype (Fin A.card → G)).map fun h => Finset.univ.image h := by
  have h1 : (fun H : X → G => clientRound1 H α A) =
      (fun H : X → G => A.image H) ∘ scaleFunEquiv α := by
    funext H
    ext g
    simp [clientRound1, blindSet, scaleFunEquiv]
  have h2 : (fun H : X → G => A.image H) =
      (fun hA : A → G => Finset.univ.image hA) ∘ A.restrict := by
    funext H
    ext g
    simp [Finset.restrict]
  let eCard : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let ePi : (A → G) ≃ (Fin A.card → G) := Equiv.piCongrLeft' (fun _ => G) eCard
  have h3 : (fun hA : A → G => Finset.univ.image hA) =
      (fun h : Fin A.card → G => Finset.univ.image h) ∘ ePi := by
    funext hA
    ext g
    simp only [Function.comp_apply, Finset.mem_image, Finset.mem_univ, true_and, ePi,
      Equiv.piCongrLeft'_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨eCard a, by simpa using ha⟩,
      fun ⟨i, hi⟩ => ⟨eCard.symm i, hi⟩⟩
  calc ((PMF.uniformOfFintype (X → G)).map fun H => clientRound1 H α A)
      = ((PMF.uniformOfFintype (X → G)).map (scaleFunEquiv α)).map fun H => A.image H := by
          rw [h1, ← PMF.map_comp]
    _ = (PMF.uniformOfFintype (X → G)).map fun H => A.image H := by
          rw [PMF.uniformOfFintype_map_equiv (scaleFunEquiv α)]
    _ = ((PMF.uniformOfFintype (X → G)).map A.restrict).map fun hA => Finset.univ.image hA := by
          rw [h2, ← PMF.map_comp]
    _ = (PMF.uniformOfFintype (A → G)).map fun hA => Finset.univ.image hA := by
          rw [PMF.uniformOfFintype_pi_map_restrict A]
    _ = ((PMF.uniformOfFintype (A → G)).map ePi).map fun h => Finset.univ.image h := by
          rw [h3, ← PMF.map_comp]
    _ = (PMF.uniformOfFintype (Fin A.card → G)).map fun h => Finset.univ.image h := by
          rw [PMF.uniformOfFintype_map_equiv ePi]

omit [DecidableEq X] in
/-- Under a uniform injective random oracle `H : X ↪ G`, the Round 1 message `clientRound1 H α A`
is exactly uniformly distributed over `A.card`-element subsets of `G`. -/
theorem map_clientRound1_embedding [Nonempty (X ↪ G)] (α : (ZMod q)ˣ) (A : Finset X) :
    ((PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientRound1 H α A) =
      PMF.uniformOfFinset ((Finset.univ : Finset G).powersetCard A.card)
        (Finset.powersetCard_nonempty.mpr (by
          rw [Finset.card_univ]
          exact (Finset.card_le_univ A).trans
            (Fintype.card_le_of_injective _ (Classical.arbitrary (X ↪ G)).injective))) := by
  have hdrop :
      ((PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientRound1 H α A) =
        (PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => A.image H := by
    have hcomp : (fun H : X ↪ G => clientRound1 H α A) =
        (fun H : X ↪ G => A.image H) ∘ scaleEmbEquiv α := by
      funext H
      ext g
      simp only [clientRound1, blindSet, Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨H a, ⟨a, ha, rfl⟩, rfl⟩
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (scaleEmbEquiv α)]
  rw [hdrop]
  set ν : PMF (Finset G) := (PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => A.image H
  let H₀ : X ↪ G := Classical.arbitrary (X ↪ G)
  let S₀ : Finset G := A.image H₀
  let P : Finset (Finset G) := (Finset.univ : Finset G).powersetCard A.card
  have hP : P.Nonempty := Finset.powersetCard_nonempty.mpr (by
    rw [Finset.card_univ]
    exact (Finset.card_le_univ A).trans (Fintype.card_le_of_injective _ H₀.injective))
  refine PMF.pmf_eq_uniformOfFinset_of_ite_const hP (c := ν S₀) fun S => ?_
  split_ifs with hS
  · have hcardS : S.card = A.card := (Finset.mem_powersetCard.mp hS).right
    have hcardS₀ : S₀.card = A.card := Finset.card_image_of_injective A H₀.injective
    obtain ⟨π, hπ⟩ := exists_perm_image_eq (hcardS₀.trans hcardS.symm)
    have hinv : ν = ((PMF.uniformOfFintype (X ↪ G)).map (permPostEmbEquiv π)).map
        fun H : X ↪ G => A.image H := by
      rw [PMF.uniformOfFintype_map_equiv]
    conv_lhs => rw [hinv, PMF.map_comp]
    simp only [ν, PMF.map_apply]
    refine tsum_congr fun H => ?_
    have himg : A.image (permPostEmbEquiv π H) = (A.image H).image π := by
      ext g
      simp [permPostEmbEquiv]
    have heq : (S = (A.image H).image π) ↔ (S₀ = A.image H) := by
      rw [← hπ]
      exact ⟨fun h => (Finset.image_injective π.injective h.symm).symm, fun h => by rw [h]⟩
    rw [Function.comp_apply, himg]
    by_cases h0 : S₀ = A.image H
    · have h1 : S = (A.image H).image π := heq.mpr h0
      simp [h0, h1]
    · have h1 : S ≠ (A.image H).image π := fun h => h0 (heq.mp h)
      simp [h0, h1]
  · dsimp only [ν]
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun H => ?_
    have hne : S ≠ A.image H := by
      intro heq
      apply hS
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [heq, Finset.card_image_of_injective A H.injective]
    simp [hne]

/-- Under a uniform random oracle `H : X → G`, the semi-honest client transcript
`clientView H α β A B` (fixed `α`, `β`; oracle restricted to `A`; honest Round 1) has the exact
same distribution as `simClientView`, depending on `B` only via `A ∩ B` and `(B \ A).card`. -/
theorem map_clientView_uniform (α β : (ZMod q)ˣ) (A B : Finset X) :
    ((PMF.uniformOfFintype (X → G)).map fun H => clientView H α β A B) =
      (PMF.uniformOfFintype (A → G)).bind fun hA =>
        (PMF.uniformOfFintype (Fin (B \ A).card → G)).map fun r =>
          simClientView A (A ∩ B) (B \ A).card α β hA r := by
  let eSplit : (X → G) ≃ (A → G) × ({x : X // x ∉ A} → G) :=
    Equiv.piEquivPiSubtypeProd (fun x => x ∈ A) (fun _ => G)
  have hsplit : PMF.uniformOfFintype (X → G) =
      (PMF.uniformOfFintype (A → G)).bind fun hA =>
        (PMF.uniformOfFintype ({x : X // x ∉ A} → G)).map fun hC => eSplit.symm (hA, hC) := by
    calc PMF.uniformOfFintype (X → G)
        = (PMF.uniformOfFintype ((A → G) × ({x : X // x ∉ A} → G))).map eSplit.symm :=
            (PMF.uniformOfFintype_map_equiv eSplit.symm).symm
      _ = ((PMF.uniformOfFintype (A → G)).bind fun hA =>
              (PMF.uniformOfFintype ({x : X // x ∉ A} → G)).map fun hC => (hA, hC)).map
            eSplit.symm := by
            rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      _ = (PMF.uniformOfFintype (A → G)).bind fun hA =>
            (PMF.uniformOfFintype ({x : X // x ∉ A} → G)).map fun hC => eSplit.symm (hA, hC) := by
            simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hsplit, PMF.map_bind]
  refine congrArg _ (funext fun hA => ?_)
  let I_B : Finset {x : X // x ∉ A} := Finset.univ.filter fun x => x.val ∈ B
  let eCard : I_B ≃ Fin (B \ A).card :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using
      card_filter_notMem_eq_card_sdiff A B)
  let eScale : (I_B → G) ≃ (Fin (B \ A).card → G) :=
    { toFun := fun f i => β • f (eCard.symm i)
      invFun := fun r x => β⁻¹ • r (eCard x)
      left_inv := fun f => funext fun x => by simp [inv_smul_smul]
      right_inv := fun r => funext fun i => by simp [smul_inv_smul] }
  have hinner (hC : {x : X // x ∉ A} → G) :
      clientView (eSplit.symm (hA, hC)) α β A B =
        simClientView A (A ∩ B) (B \ A).card α β hA (eScale (I_B.restrict hC)) := by
    have hrest : A.restrict (eSplit.symm (hA, hC)) = hA := by
      funext x
      simp [eSplit, Finset.restrict, Equiv.piEquivPiSubtypeProd_symm_apply]
    have himgA : A.image (eSplit.symm (hA, hC)) = Finset.univ.image hA := by
      ext g
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, by simp [eSplit, hx]⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, by simp [eSplit, hx]⟩
    have himgInter : ((A ∩ B).image (eSplit.symm (hA, hC))) =
        (A.attach.filter fun x => x.val ∈ A ∩ B).image hA := by
      ext g
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Finset.mem_attach,
        true_and]
      constructor
      · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
        exact ⟨⟨x, hxA⟩, ⟨hxA, hxB⟩, by simp [eSplit, hxA]⟩
      · rintro ⟨⟨x, hxA⟩, ⟨_, hxB⟩, rfl⟩
        exact ⟨x, ⟨hxA, hxB⟩, by simp [eSplit, hxA]⟩
    have himgDiff : blindSet β ((B \ A).image (eSplit.symm (hA, hC))) =
        Finset.univ.image (eScale (I_B.restrict hC)) := by
      ext g
      simp only [blindSet, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, eScale]
      constructor
      · rintro ⟨_, ⟨x, ⟨hxB, hxA⟩, rfl⟩, rfl⟩
        have hxI : (⟨x, hxA⟩ : {y : X // y ∉ A}) ∈ I_B := by simp [I_B, hxB]
        refine ⟨eCard ⟨⟨x, hxA⟩, hxI⟩, ?_⟩
        simp [eSplit, hxA, Finset.restrict]
      · rintro ⟨i, rfl⟩
        let y := eCard.symm i
        have hyB : y.val.val ∈ B := by
          have := y.property
          simp only [I_B, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        refine ⟨eSplit.symm (hA, hC) y.val.val,
          ⟨y.val.val, ⟨hyB, y.val.property⟩, rfl⟩, ?_⟩
        simp [eSplit, y.val.property, Finset.restrict, y]
    have hsplit_union : (A ∩ B) ∪ (B \ A) = B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ A <;> simp [hx]
    have hsplitB : blindSet β (B.image (eSplit.symm (hA, hC))) =
        blindSet β ((A ∩ B).image (eSplit.symm (hA, hC))) ∪
          blindSet β ((B \ A).image (eSplit.symm (hA, hC))) := by
      rw [← blindSet_union, ← Finset.image_union, hsplit_union]
    ext
    · simp only [clientView, simClientView, hrest]
    · simp only [clientView, simClientView, serverRound2, clientRound1, himgA]
    · simp only [clientView, simClientView, serverRound2, clientRound1]
      rw [hsplitB, himgInter, himgDiff]
  rw [PMF.map_comp]
  have hcomp : (fun hC : {x : X // x ∉ A} → G => clientView (eSplit.symm (hA, hC)) α β A B) =
      (fun r => simClientView A (A ∩ B) (B \ A).card α β hA r) ∘ eScale ∘ I_B.restrict := by
    funext hC
    exact hinner hC
  calc ((PMF.uniformOfFintype ({x : X // x ∉ A} → G)).map
          (fun x => clientView (eSplit.symm (hA, x)) α β A B))
      = (((PMF.uniformOfFintype ({x : X // x ∉ A} → G)).map I_B.restrict).map eScale).map
          fun r => simClientView A (A ∩ B) (B \ A).card α β hA r := by
          rw [hcomp, ← PMF.map_comp, ← PMF.map_comp]
    _ = ((PMF.uniformOfFintype (I_B → G)).map eScale).map
          fun r => simClientView A (A ∩ B) (B \ A).card α β hA r := by
          rw [PMF.uniformOfFintype_pi_map_restrict I_B]
    _ = (PMF.uniformOfFintype (Fin (B \ A).card → G)).map
          fun r => simClientView A (A ∩ B) (B \ A).card α β hA r := by
          rw [PMF.uniformOfFintype_map_equiv eScale]

/-- Under a uniform injective random oracle `H : X ↪ G`, replacing `B₁` with any `B₂` sharing the
same intersection `A ∩ B₁ = A ∩ B₂` and cardinality `B₁.card = B₂.card` leaves the semi-honest
client transcript distribution (fixed `α`, `β`; oracle on `A`; honest Round 1) unchanged. -/
theorem map_clientView_embedding_eq_of_inter_eq_card_eq [Nonempty (X ↪ G)] (α β : (ZMod q)ˣ)
    {A B₁ B₂ : Finset X} (hinter : A ∩ B₁ = A ∩ B₂) (hcard : B₁.card = B₂.card) :
    ((PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientView H α β A B₁) =
      (PMF.uniformOfFintype (X ↪ G)).map fun H : X ↪ G => clientView H α β A B₂ := by
  obtain ⟨π, hfix, himg⟩ := exists_perm_fixing_image_eq hinter hcard
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (permPreEmbEquiv π), PMF.map_comp]
  congr 1
  funext H
  have hrest : A.restrict (permPreEmbEquiv π H) = A.restrict H := by
    funext x
    simp [permPreEmbEquiv, Finset.restrict, hfix x.val x.property]
  have himgA : clientRound1 (permPreEmbEquiv π H) α A = clientRound1 H α A := by
    simp only [clientRound1]
    congr 1
    ext g
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hgx⟩
      refine ⟨x, hx, ?_⟩
      change H (π x) = g at hgx
      rwa [hfix x hx] at hgx
    · rintro ⟨x, hx, hgx⟩
      refine ⟨x, hx, ?_⟩
      change H (π x) = g
      rwa [hfix x hx]
  have himgB : clientRound1 (permPreEmbEquiv π H) β B₁ = clientRound1 H β B₂ := by
    simp only [clientRound1]
    congr 1
    rw [← himg, Finset.image_image]
    rfl
  ext
  · simp [clientView, hrest]
  · simp [clientView, serverRound2, himgA]
  · simp [clientView, serverRound2, himgB]

/-- In the idealized independent-blinding model (`idealServerRound2`), replacing the unmatched items
`B₁ \ A` by any other set matching on `A ∩ B₁ = A ∩ B₂` and `B₁.card = B₂.card` induces the exact
same Round 2 distribution for every fixed `H`, `α`, and `β`. -/
theorem map_idealServerRound2_eq_of_inter_eq_card_eq (H : X → G) (α β : (ZMod q)ˣ)
    {A B₁ B₂ : Finset X} (hinter : A ∩ B₁ = A ∩ B₂) (hcard : B₁.card = B₂.card) :
    ((PMF.uniformOfFintype (X → G)).map fun r => idealServerRound2 H r α β A B₁) =
      (PMF.uniformOfFintype (X → G)).map fun r => idealServerRound2 H r α β A B₂ := by
  obtain ⟨π, hfix, himg⟩ := exists_perm_fixing_image_eq hinter hcard
  let ePi : (X → G) ≃ (X → G) :=
    { toFun := fun r x => r (π x)
      invFun := fun r x => r (π.symm x)
      left_inv := fun r => funext fun x => congrArg r (π.apply_symm_apply x)
      right_inv := fun r => funext fun x => congrArg r (π.symm_apply_apply x) }
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv ePi, PMF.map_comp]
  congr 1
  funext r
  have hsdiff : (B₁ \ A).image (ePi r) = (B₂ \ A).image r := by
    ext g
    simp only [Finset.mem_image, Finset.mem_sdiff, ePi, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨x, ⟨hxB₁, hxA⟩, rfl⟩
      have hmemB₂ : π x ∈ B₂ := himg ▸ Finset.mem_image_of_mem π hxB₁
      have hnotA : π x ∉ A := fun h => hxA (π.injective (hfix (π x) h) ▸ h)
      exact ⟨π x, ⟨hmemB₂, hnotA⟩, rfl⟩
    · rintro ⟨y, ⟨hyB₂, hyA⟩, rfl⟩
      obtain ⟨x, hxB₁, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hyB₂)
      have hxA : x ∉ A := fun h => hyA (by rw [hfix x h]; exact h)
      exact ⟨x, ⟨hxB₁, hxA⟩, rfl⟩
  simp only [Function.comp_apply, idealServerRound2, hinter, hsdiff]

end RandomOracleAndIdeal

end Privacy

end Cslib.Crypto.Protocols.DHPSI
