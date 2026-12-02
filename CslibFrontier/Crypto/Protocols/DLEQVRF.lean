/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Probability.Uniform

/-!
# DLEQ-Based Verifiable Random Function (ECVRF-Style) Core

This module formalizes the algebraic evaluation, interactive / explicit-challenge proof and
verification, two-fork soundness and output uniqueness, fixed-challenge special honest-verifier
zero-knowledge simulation, and prime-order output uniformity core of a Diffie–Hellman equality
(`DLEQ`) verifiable random function (`ECVRF`-style, Goldberg, Reyzin, Papadopoulos, and Včelák,
RFC 9381, 2023; Chaum and Pedersen, CRYPTO 1992).

Working additively in a prime-order or modulus-`q` `ZMod q`-module `G` (`[NeZero q]` for `PMF`
laws and verification; `[Fact q.Prime]` where scalar inversion or primality is required) directly on
top of `SigmaProtocol.chaumPedersen`, with the public verification key `sk • g` against the
generator `g`:
* `gamma q sk H x := sk • H x` evaluates the pre-output group element for input hash `H x`;
* `eval q outHash sk H x := outHash (gamma q sk H x)` applies the final output hash `outHash`;
* `prove`, `verify`, `proveDist`, and `simProof` wrap `SigmaProtocol.chaumPedersen` and
  `SigmaProtocol.linearSimulate` on the statement `(H x, pk, γ)`.

## Main definitions

* `Cslib.Crypto.Protocols.DLEQVRF.gamma`: VRF pre-output group element `sk • H x`.
* `Cslib.Crypto.Protocols.DLEQVRF.eval`: final VRF output `outHash (sk • H x)`.
* `Cslib.Crypto.Protocols.DLEQVRF.prove`: deterministic commitment-response pair for nonce `r` and
  challenge `c`.
* `Cslib.Crypto.Protocols.DLEQVRF.verify`: Chaum–Pedersen proof verifier for `(H x, pk, γ)`.
* `Cslib.Crypto.Protocols.DLEQVRF.proveDist`: honest Chaum–Pedersen prover transcript
  distribution at fixed challenge `c`.
* `Cslib.Crypto.Protocols.DLEQVRF.simProof`: public-only Chaum–Pedersen simulator delegating to
  `SigmaProtocol.linearSimulate`.

## Main results

* `Cslib.Crypto.Protocols.DLEQVRF.verify_eq_true_iff`: verification characterization matching the
  Chaum–Pedersen equations `z • g = t₁ + ι c • pk` and `z • H x = t₂ + ι c • γ`.
* `Cslib.Crypto.Protocols.DLEQVRF.verify_prove`: completeness for every secret key `sk`, nonce
  `r`, and challenge `c`.
* `Cslib.Crypto.Protocols.DLEQVRF.gamma_eq_of_fork`,
  `Cslib.Crypto.Protocols.DLEQVRF.gamma_unique_of_forks`: over prime order `[Fact q.Prime]` with
  `g ≠ 0`, any accepting distinct-challenge Chaum–Pedersen fork forces `γ = gamma q sk H x`
  (by `SigmaProtocol.chaumPedersen_eq_smul_of_accepts`), and any two fork-verified pre-outputs
  `(γ₁, γ₂)` are equal, hence so are the outputs `outHash γ₁` and `outHash γ₂`, without assuming
  `sk` as an input.
* `Cslib.Crypto.Protocols.DLEQVRF.simProof_accepts`,
  `Cslib.Crypto.Protocols.DLEQVRF.simProof_eq_proveDist`: every simulated transcript is accepting
  even without a valid witness, and for the honest `(sk • g, gamma q sk H x)` the simulator
  reproduces `proveDist` at every fixed challenge `c`.
* `Cslib.Crypto.Protocols.DLEQVRF.map_gamma_uniform`: for prime `q`, `Fintype.card G = q`, and
  `H x ≠ 0`, sampling `sk` uniformly over `ZMod q` yields exact `PMF.uniformOfFintype G` for
  `gamma q sk H x`.

## Scope

* This module covers the algebraic VRF evaluation, interactive / explicit-challenge Chaum–Pedersen
  delegation (`SigmaProtocol.chaumPedersen`), two-fork pre-output uniqueness, special HVZK
  simulation (`SigmaProtocol.chaumPedersen_specialHVZK`), and finite-type `PMF` uniformity of `γ`.
* `map_gamma_uniform` is a statement about `γ` alone. Together with the public key `sk • g` the
  pre-output `sk • H x` is a Diffie–Hellman pair and is not independent of it; pseudorandomness of
  the output given the public key is the DDH statement, which is out of scope.
* Computational DDH pseudorandomness, random-oracle modeling of `H` and `outHash`, non-interactive
  Fiat–Shamir challenge binding, cofactor clearing, and elliptic-curve byte encodings are out of
  scope.
* Degenerate boundaries are preserved explicitly: `g = 0` lets `gamma_eq_of_fork` and
  `gamma_unique_of_forks` fail (any scalar share satisfies `sk' • 0 = 0`), `H x = 0` collapses
  `gamma = 0` for all `sk`, and `simProof_accepts` generates valid single-challenge transcripts even
  for false `γ' ≠ sk • H x` when no second distinct-challenge fork is present.
-/

public section

namespace Cslib.Crypto.Protocols.DLEQVRF

open Cslib.Crypto.Protocols
open Cslib.Probability

section Definitions

variable {G X C : Type} {β : Type*} [AddCommGroup G]

/-- VRF pre-output group element `gamma q sk H x = sk • H x`. -/
@[expose] def gamma (q : ℕ) [Module (ZMod q) G] (sk : ZMod q) (H : X → G) (x : X) : G :=
  sk • H x

/-- VRF output `eval q outHash sk H x = outHash (gamma q sk H x)`. -/
@[expose] def eval (q : ℕ) [Module (ZMod q) G] (outHash : G → β) (sk : ZMod q) (H : X → G)
    (x : X) : β :=
  outHash (gamma q sk H x)

/-- Deterministic Chaum–Pedersen VRF proof transcript `((r • g, r • H x), r + ι c • sk)` for nonce
`r` and challenge `c`. -/
@[expose] def prove {q : ℕ} [Module (ZMod q) G] (ι : C ↪ ZMod q) (g : G) (sk : ZMod q)
    (H : X → G) (x : X) (r : ZMod q) (c : C) : (G × G) × ZMod q :=
  ((r • g, r • H x), r + ι c • sk)

/-- Chaum–Pedersen VRF verifier checking `(H x, pk, γ)` via `SigmaProtocol.chaumPedersen`. -/
@[expose] noncomputable def verify {q : ℕ} [NeZero q] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g pk : G) (H : X → G) (x : X) (γ : G) (pf : (G × G) × ZMod q) (c : C) :
    Bool :=
  match pf with
  | (t, z) => (SigmaProtocol.chaumPedersen ι g).verify (H x, pk, γ) t c z

/-- Honest Chaum–Pedersen prover transcript distribution at challenge `c` on
`(H x, sk • g, gamma q sk H x)`. -/
@[expose] noncomputable def proveDist {q : ℕ} [NeZero q] [Module (ZMod q) G] [DecidableEq G]
    (ι : C ↪ ZMod q) (g : G) (sk : ZMod q) (H : X → G) (x : X) :
    C → PMF ((G × G) × ZMod q) :=
  (SigmaProtocol.chaumPedersen ι g).transcript sk (H x, sk • g, gamma q sk H x)

/-- Public-only Chaum–Pedersen VRF simulator delegating directly to `SigmaProtocol.linearSimulate`.
-/
@[expose] noncomputable def simProof {q : ℕ} [NeZero q] [Module (ZMod q) G]
    (ι : C ↪ ZMod q) (g pk : G) (H : X → G) (x : X) (γ : G) (c : C) :
    PMF ((G × G) × ZMod q) :=
  SigmaProtocol.linearSimulate
    (fun s => (LinearMap.toSpanSingleton (ZMod q) G g).prod
      (LinearMap.toSpanSingleton (ZMod q) G (match s with | (u, _, _) => u)))
    (fun s => match s with | (_, v, w) => (v, w))
    ι (H x, pk, γ) c

end Definitions

section CompletenessAndSimulation

variable {q : ℕ} [NeZero q] {G X C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Verification succeeds iff `(z • g = t₁ + ι c • pk) ∧ (z • H x = t₂ + ι c • γ)`. -/
@[simp] theorem verify_eq_true_iff {ι : C ↪ ZMod q} {g pk : G} {H : X → G} {x : X}
    {γ : G} {t₁ t₂ : G} {c : C} {z : ZMod q} :
    verify ι g pk H x γ ((t₁, t₂), z) c = true ↔
      z • g = t₁ + ι c • pk ∧ z • H x = t₂ + ι c • γ :=
  SigmaProtocol.chaumPedersen_accepts_iff (ι := ι) (g := g)

/-- Honest completeness: `prove` always passes `verify` against the public key `sk • g` and
`gamma q sk H x`. -/
theorem verify_prove (ι : C ↪ ZMod q) (g : G) (sk : ZMod q) (H : X → G) (x : X)
    (r : ZMod q) (c : C) :
    verify ι g (sk • g) H x (gamma q sk H x) (prove ι g sk H x r c) c = true := by
  have hmem : prove ι g sk H x r c ∈ (proveDist ι g sk H x c).support := by
    rw [proveDist, SigmaProtocol.chaumPedersen, SigmaProtocol.linear_transcript,
      PMF.mem_support_map_iff]
    refine ⟨r, ?_, rfl⟩
    change (PMF.uniformOfFintype (ZMod q)) r ≠ 0
    rw [PMF.uniformOfFintype_apply, ZMod.card]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top q)
  exact SigmaProtocol.chaumPedersen_complete (ι := ι) (g := g) sk
    (H x, sk • g, gamma q sk H x) ⟨rfl, rfl⟩ c _ hmem

/-- Every transcript in `simProof`'s support satisfies `verify`, even for false `γ` without a valid
secret key witness. -/
theorem simProof_accepts (ι : C ↪ ZMod q) (g pk : G) (H : X → G) (x : X) (γ : G) (c : C)
    {t : G × G} {z : ZMod q} (hmem : (t, z) ∈ (simProof ι g pk H x γ c).support) :
    verify ι g pk H x γ (t, z) c = true := by
  have hhv := SigmaProtocol.chaumPedersen_specialHVZK (q := q) (G := G) (ι := ι) (g := g)
  dsimp only [simProof] at hmem
  exact hhv.accepts (H x, pk, γ) c (t, z) hmem

/-- Fixed-challenge special HVZK: for the honest public key `sk • g` and pre-output
`gamma q sk H x`, `simProof` equals `proveDist` at every challenge `c`. -/
theorem simProof_eq_proveDist (ι : C ↪ ZMod q) (g : G) (sk : ZMod q) (H : X → G) (x : X) (c : C) :
    simProof ι g (sk • g) H x (gamma q sk H x) c = proveDist ι g sk H x c := by
  have hhv := SigmaProtocol.chaumPedersen_specialHVZK (q := q) (G := G) (ι := ι) (g := g)
  have htr := hhv.transcript_eq sk (H x, sk • g, gamma q sk H x) ⟨rfl, rfl⟩ c
  dsimp only [simProof, proveDist]
  rw [← htr]

end CompletenessAndSimulation

section SoundnessAndUniformity

variable {q : ℕ} [Fact q.Prime] {G X C : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Two-fork soundness: over prime order `q` with `g ≠ 0`, any accepting distinct-challenge
Chaum–Pedersen fork against the public key `sk • g` forces `γ = gamma q sk H x`. This is
`SigmaProtocol.chaumPedersen_eq_smul_of_accepts` in the vocabulary of the VRF. -/
theorem gamma_eq_of_fork [DecidableEq G] (ι : C ↪ ZMod q) {g : G} (hg : g ≠ 0) (sk : ZMod q)
    (H : X → G) (x : X) {γ : G} {t : G × G} {c₁ c₂ : C} {z₁ z₂ : ZMod q} (hc : c₁ ≠ c₂)
    (hacc₁ : verify ι g (sk • g) H x γ (t, z₁) c₁ = true)
    (hacc₂ : verify ι g (sk • g) H x γ (t, z₂) c₂ = true) :
    γ = gamma q sk H x :=
  SigmaProtocol.chaumPedersen_eq_smul_of_accepts (ι := ι) hg hc hacc₁ hacc₂

/-- Public-key output uniqueness: for any public key `pk` (without knowing `sk`) and `g ≠ 0`, any
two 2-fork-verified pre-outputs `γ₁, γ₂` on `(pk, H x)` are equal. -/
theorem gamma_unique_of_forks [DecidableEq G] (ι : C ↪ ZMod q) {g : G} (hg : g ≠ 0) (pk : G)
    (H : X → G) (x : X) {γ₁ γ₂ : G}
    {t₁ t₂ : G × G} {c₁ c₁' c₂ c₂' : C} {z₁ z₁' z₂ z₂' : ZMod q}
    (hc₁ : c₁ ≠ c₁') (hacc₁ : verify ι g pk H x γ₁ (t₁, z₁) c₁ = true)
    (hacc₁' : verify ι g pk H x γ₁ (t₁, z₁') c₁' = true)
    (hc₂ : c₂ ≠ c₂') (hacc₂ : verify ι g pk H x γ₂ (t₂, z₂) c₂ = true)
    (hacc₂' : verify ι g pk H x γ₂ (t₂, z₂') c₂' = true) :
    γ₁ = γ₂ := by
  obtain ⟨hpk, hγ₁⟩ := SigmaProtocol.chaumPedersen_specialSoundness (ι := ι) (g := g)
    (H x, pk, γ₁) t₁ c₁ z₁ c₁' z₁' hc₁ hacc₁ hacc₁'
  rw [← hpk] at hacc₂ hacc₂'
  rw [← hγ₁]
  exact (gamma_eq_of_fork ι hg _ H x hc₂ hacc₂ hacc₂').symm

/-- Prime-order uniformity of `gamma`: when `Fintype.card G = q` and `H x ≠ 0`, sampling `sk`
uniformly over `ZMod q` yields `PMF.uniformOfFintype G` for `gamma q sk H x`. -/
theorem map_gamma_uniform [Fintype G] (H : X → G) (x : X) (hx : H x ≠ 0)
    (hcard : Fintype.card G = q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun sk => gamma q sk H x) = PMF.uniformOfFintype G := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton (ZMod q) G (H x)) :=
    fun a b hab => smul_left_injective (ZMod q) hx hab
  have hcardEq : Fintype.card (ZMod q) = Fintype.card G := by
    rw [ZMod.card, hcard]
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton (ZMod q) G (H x)) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcardEq⟩).surjective
  exact PMF.uniformOfFintype_map_addHom
    (LinearMap.toSpanSingleton (ZMod q) G (H x)).toAddMonoidHom hsurj

end SoundnessAndUniformity

end Cslib.Crypto.Protocols.DLEQVRF
