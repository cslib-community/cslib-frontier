/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FROST

/-!
# Tests for FROST two-round threshold Schnorr signatures

Executable `decide` checks, Shamir threshold instantiations, exact `PMF` checks, and negative
boundary witnesses for `Cslib.Crypto.Protocols.FROST` over `ZMod 7` and `ZMod 11` (all fixtures
hoisted to `@[expose] def` with no `let` bindings in theorem types):

1. `ZMod 7` (`g = 1`, `f(X) = 5 + 3X`, `sk = 5`, `pk = 5`): two distinct `2`-quorums `{0, 1}` and
   `{1, 2}` both pass individual `verifyShare` and aggregate to standard Schnorr signatures
   verifying against the exact same `pk = 5`.
2. `ZMod 11` (`g = 2`, `f(X) = 7 + 4X`, `sk = 7`, `pk = 3`): quorum `{0, 2}` passes `verifyShare`
   and aggregate `verify`, while tampering the aggregate scalar breaks `verify`.
3. Identifiable abort: corrupting party `1`'s partial signature breaks aggregate `verify`, leaves
   party `0` passing `verifyShare`, and flags party `1` as failing `verifyShare`.
4. Negative boundary witnesses: reusing a nonce pair with `ρ = 0` (or identical `ρ`) across
   distinct challenges recovers the signer's secret share; degenerate `g = 0` allows an invalid
   partial signature to pass `verifyShare`.
5. Direct instantiations of `verify_aggregate_shamir` (on both `{0, 1}` and `{1, 2}`),
   `map_aggEffectiveNonce_uniform`, `map_partialSign_uniform`, and
   `map_realShareTranscript_eq_simShareTranscript` over `ZMod 7`.
-/

public section

namespace CslibFrontierTests.Crypto.FROST

open Cslib.Crypto.Protocols.FROST
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

/-- Quorum `{0, 1}` of `Fin 3`. -/
@[expose] def quorum01 : Finset (Fin 3) := {0, 1}

/-- Quorum `{1, 2}` of `Fin 3`. -/
@[expose] def quorum12 : Finset (Fin 3) := {1, 2}

/-- Quorum `{0, 2}` of `Fin 3`. -/
@[expose] def quorum02 : Finset (Fin 3) := {0, 2}

/-- Signature challenge hash `H_sig R pk m` on `ZMod 7`. -/
@[expose] def hSig7 (R pk : ZMod 7) (m : Fin 2) : ZMod 7 :=
  2 * R + 3 * pk + (m.val : ZMod 7) + 1

/-- Binding-factor hash `H_bind i m tag` on `ZMod 7`. -/
@[expose] def hBind7 (i : Fin 3) (m : Fin 2) (tag : ZMod 7) : ZMod 7 :=
  (i.val : ZMod 7) + 2 * (m.val : ZMod 7) + tag + 1

/-- Shamir shares of `f(X) = 5 + 3X` at evaluation points `1, 2, 3` in `ZMod 7`. -/
@[expose] def shares7 : Fin 3 → ZMod 7
  | 0 => 1
  | 1 => 4
  | 2 => 0

/-- Per-signer nonce pairs on `ZMod 7`. -/
@[expose] def nonces7 : Fin 3 → NoncePair 7
  | 0 => ⟨2, 5⟩
  | 1 => ⟨4, 3⟩
  | 2 => ⟨6, 1⟩

/-- Lagrange weights at `0` for `quorum01 = {0, 1}` (points `1, 2`) in `ZMod 7`. -/
@[expose] def lam01Mod7 : Fin 3 → ZMod 7
  | 0 => 2
  | 1 => 6
  | 2 => 0

/-- Lagrange weights at `0` for `quorum12 = {1, 2}` (points `2, 3`) in `ZMod 7`. -/
@[expose] def lam12Mod7 : Fin 3 → ZMod 7
  | 0 => 0
  | 1 => 3
  | 2 => 5

/-- Round-1 commitment map on `ZMod 7` with generator `g = 1`. -/
@[expose] def commits7 (i : Fin 3) : CommitPair (ZMod 7) :=
  commitNonces (1 : ZMod 7) (nonces7 i)

/-- Verification shares on `ZMod 7` with generator `g = 1`. -/
@[expose] def vk7 (i : Fin 3) : ZMod 7 :=
  shares7 i • (1 : ZMod 7)

/-- Binding factors on `ZMod 7` for message `0` and tag `1`. -/
@[expose] def rho7A (i : Fin 3) : ZMod 7 :=
  hBind7 i 0 1

/-- Binding factors on `ZMod 7` for message `0` and tag `2`. -/
@[expose] def rho7B (i : Fin 3) : ZMod 7 :=
  hBind7 i 0 2

/-- Group commitment for `quorum01` on `ZMod 7`. -/
@[expose] def groupR01Mod7 : ZMod 7 :=
  groupCommit quorum01 commits7 rho7A

/-- Group commitment for `quorum12` on `ZMod 7`. -/
@[expose] def groupR12Mod7 : ZMod 7 :=
  groupCommit quorum12 commits7 rho7B

/-- Honest partial signatures for `quorum01` on `ZMod 7` (`pk = 5, m = 0`). -/
@[expose] def sigShares01Mod7 (i : Fin 3) : ZMod 7 :=
  partialSign (nonces7 i) (rho7A i) (lam01Mod7 i) (shares7 i) (hSig7 groupR01Mod7 5 0)

/-- Honest partial signatures for `quorum12` on `ZMod 7` (`pk = 5, m = 0`). -/
@[expose] def sigShares12Mod7 (i : Fin 3) : ZMod 7 :=
  partialSign (nonces7 i) (rho7B i) (lam12Mod7 i) (shares7 i) (hSig7 groupR12Mod7 5 0)

/-- Corrupted partial signatures for `quorum01` where party `1` adds `1`. -/
@[expose] def badSigShares01Mod7 (i : Fin 3) : ZMod 7 :=
  if i = 1 then sigShares01Mod7 i + 1 else sigShares01Mod7 i

/-- Signature challenge hash `H_sig R pk m` on `ZMod 11`. -/
@[expose] def hSig11 (R pk : ZMod 11) (m : Fin 2) : ZMod 11 :=
  3 * R + 2 * pk + (m.val : ZMod 11) + 4

/-- Shamir shares of `f(X) = 7 + 4X` at evaluation points `1, 2, 3` in `ZMod 11`. -/
@[expose] def shares11 : Fin 3 → ZMod 11
  | 0 => 0
  | 1 => 4
  | 2 => 8

/-- Per-signer nonce pairs on `ZMod 11`. -/
@[expose] def nonces11 : Fin 3 → NoncePair 11
  | 0 => ⟨3, 2⟩
  | 1 => ⟨1, 9⟩
  | 2 => ⟨5, 6⟩

/-- Lagrange weights at `0` for `quorum02 = {0, 2}` (points `1, 3`) in `ZMod 11`. -/
@[expose] def lam02Mod11 : Fin 3 → ZMod 11
  | 0 => 7
  | 1 => 0
  | 2 => 5

/-- Binding factors on `ZMod 11`. -/
@[expose] def rho11 (i : Fin 3) : ZMod 11 :=
  2 * (i.val : ZMod 11) + 3

/-- Round-1 commitments on `ZMod 11` with non-`1` generator `g = 2`. -/
@[expose] def commits11 (i : Fin 3) : CommitPair (ZMod 11) :=
  commitNonces (2 : ZMod 11) (nonces11 i)

/-- Group commitment for `quorum02` on `ZMod 11`. -/
@[expose] def groupR02Mod11 : ZMod 11 :=
  groupCommit quorum02 commits11 rho11

/-- Honest partial signatures for `quorum02` on `ZMod 11` (`pk = 7 • 2 = 3, m = 1`). -/
@[expose] def sigShares02Mod11 (i : Fin 3) : ZMod 11 :=
  partialSign (nonces11 i) (rho11 i) (lam02Mod11 i) (shares11 i) (hSig11 groupR02Mod11 3 1)

/-- Executable checks over `ZMod 7` (`g = 1`, two distinct quorums `{0, 1}` and `{1, 2}` against
the same `pk = 5`) and `ZMod 11` (`g = 2`, quorum `{0, 2}` against `pk = 3`). -/
theorem two_quorums_and_zmod11_decide :
    quorum01 ≠ quorum12 ∧
    (∑ i ∈ quorum01, lam01Mod7 i * shares7 i = 5) ∧
    (∑ i ∈ quorum12, lam12Mod7 i * shares7 i = 5) ∧
    (∀ i ∈ quorum01,
      verifyShare (1 : ZMod 7) (commits7 i) (rho7A i) (lam01Mod7 i)
        (hSig7 groupR01Mod7 5 0) (vk7 i) (sigShares01Mod7 i)) ∧
    verify (1 : ZMod 7) hSig7 5 0 (aggregate quorum01 groupR01Mod7 sigShares01Mod7) ∧
    (∀ i ∈ quorum12,
      verifyShare (1 : ZMod 7) (commits7 i) (rho7B i) (lam12Mod7 i)
        (hSig7 groupR12Mod7 5 0) (vk7 i) (sigShares12Mod7 i)) ∧
    verify (1 : ZMod 7) hSig7 5 0 (aggregate quorum12 groupR12Mod7 sigShares12Mod7) ∧
    (∀ i ∈ quorum02,
      verifyShare (2 : ZMod 11) (commits11 i) (rho11 i) (lam02Mod11 i)
        (hSig11 groupR02Mod11 3 1) (shares11 i • (2 : ZMod 11)) (sigShares02Mod11 i)) ∧
    verify (2 : ZMod 11) hSig11 3 1 (aggregate quorum02 groupR02Mod11 sigShares02Mod11) ∧
    ¬ verify (2 : ZMod 11) hSig11 3 1
        ⟨groupR02Mod11, (aggregate quorum02 groupR02Mod11 sigShares02Mod11).z + 1⟩ := by
  decide

/-- Identifiable abort and negative boundary witnesses over `ZMod 7`:
(1) corrupting party `1` breaks aggregate verification while blaming party `1` alone;
(2) disabled binding (`ρ = 0`) with reused hiding nonce recovers `shares7 0 = 1`;
(3) degenerate `g = 0` accepts an arbitrary wrong share `4 ≠ partialSign ...`. -/
theorem abort_and_negative_boundaries_decide :
    ¬ verify (1 : ZMod 7) hSig7 5 0 (aggregate quorum01 groupR01Mod7 badSigShares01Mod7) ∧
    verifyShare (1 : ZMod 7) (commits7 0) (rho7A 0) (lam01Mod7 0)
      (hSig7 groupR01Mod7 5 0) (vk7 0) (badSigShares01Mod7 0) ∧
    ¬ verifyShare (1 : ZMod 7) (commits7 1) (rho7A 1) (lam01Mod7 1)
      (hSig7 groupR01Mod7 5 0) (vk7 1) (badSigShares01Mod7 1) ∧
    (partialSign ⟨2, 5⟩ (0 : ZMod 7) (lam01Mod7 0) (shares7 0) 1 -
        partialSign ⟨2, 4⟩ (0 : ZMod 7) (lam01Mod7 0) (shares7 0) 4) *
      (lam01Mod7 0 * (1 - 4))⁻¹ = shares7 0 ∧
    (4 : ZMod 7) ≠ partialSign (nonces7 0) (rho7A 0) (lam01Mod7 0) (shares7 0) 2 ∧
    verifyShare (0 : ZMod 7) (commitNonces 0 (nonces7 0)) (rho7A 0) (lam01Mod7 0) 2
      (shares7 0 • (0 : ZMod 7)) 4 := by
  decide +kernel

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Shamir parameters for `3` parties with evaluation points `1, 2, 3` and threshold `1`
(quorum size `2`) over `ZMod 7`. -/
@[expose] def shamirParams7 : Shamir.Params (ZMod 7) (Fin 3) where
  point i := (i.val : ZMod 7) + 1
  threshold := 1
  point_nonzero := by decide
  point_injective := by decide
  threshold_lt_card := by decide

/-- Linear tail coefficient `3` corresponding to `f(X) = 5 + 3X` over `ZMod 7`. -/
@[expose] def shamirRand7 : Shamir.Randomness shamirParams7 :=
  fun _ => 3

/-- Direct instantiations of `verify_aggregate_shamir` (on two distinct authorized quorums against
the same group key `5 • 1`), `map_aggEffectiveNonce_uniform`, `map_partialSign_uniform`, and
`map_realShareTranscript_eq_simShareTranscript` over `ZMod 7`. -/
theorem shamir_and_pmf_zmod7 :
    verify (1 : ZMod 7) hSig7 ((5 : ZMod 7) • (1 : ZMod 7)) 0
      (aggregate quorum01
        (groupCommit quorum01 (fun i => commitNonces 1 (nonces7 i)) (fun i => hBind7 i 0 1))
        (fun i => partialSign (nonces7 i) (hBind7 i 0 1) (shamirWeight shamirParams7 quorum01 i)
          (Shamir.share shamirParams7 shamirRand7 5 i)
          (hSig7
            (groupCommit quorum01 (fun i => commitNonces 1 (nonces7 i)) (fun i => hBind7 i 0 1))
            ((5 : ZMod 7) • (1 : ZMod 7)) 0))) ∧
    verify (1 : ZMod 7) hSig7 ((5 : ZMod 7) • (1 : ZMod 7)) 0
      (aggregate quorum12
        (groupCommit quorum12 (fun i => commitNonces 1 (nonces7 i)) (fun i => hBind7 i 0 2))
        (fun i => partialSign (nonces7 i) (hBind7 i 0 2) (shamirWeight shamirParams7 quorum12 i)
          (Shamir.share shamirParams7 shamirRand7 5 i)
          (hSig7
            (groupCommit quorum12 (fun i => commitNonces 1 (nonces7 i)) (fun i => hBind7 i 0 2))
            ((5 : ZMod 7) • (1 : ZMod 7)) 0))) ∧
    (PMF.uniformOfFintype (NoncePair 7)).map
        (fun np => aggEffectiveNonce quorum01 (Function.update nonces7 0 np) rho7A) 4 =
      (7 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (NoncePair 7)).map
        (fun np => partialSign np (rho7A 0) (lam01Mod7 0) (shares7 0) 2) 3 =
      (7 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (NoncePair 7)).map
        (fun np => ShareTranscript.mk (commitNonces (1 : ZMod 7) np)
          (partialSign np (rho7A 0) (lam01Mod7 0) (shares7 0) 2)) =
      (PMF.uniformOfFintype (ZMod 7 × ZMod 7)).map
        (fun
          | (z, e) =>
            simShareTranscript (1 : ZMod 7) (vk7 0) (rho7A 0) (lam01Mod7 0) 2 z e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact verify_aggregate_shamir shamirParams7 shamirRand7 5
      (by simp [Shamir.authorized, quorum01, shamirParams7]) (1 : ZMod 7)
      nonces7 hBind7 (1 : ZMod 7) hSig7 0
  · exact verify_aggregate_shamir shamirParams7 shamirRand7 5
      (by simp [Shamir.authorized, quorum12, shamirParams7]) (1 : ZMod 7)
      nonces7 hBind7 (2 : ZMod 7) hSig7 0
  · rw [map_aggEffectiveNonce_uniform quorum01 (by decide) nonces7 rho7A,
      PMF.uniformOfFintype_apply, ZMod.card]
    rfl
  · rw [map_partialSign_uniform, PMF.uniformOfFintype_apply, ZMod.card]
    rfl
  · exact map_realShareTranscript_eq_simShareTranscript (1 : ZMod 7)
      (rho7A 0) (lam01Mod7 0) (shares7 0) 2

end CslibFrontierTests.Crypto.FROST
