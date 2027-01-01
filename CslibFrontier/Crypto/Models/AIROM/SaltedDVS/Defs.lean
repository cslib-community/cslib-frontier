/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Salted Random-Oracle Strong Designated-Verifier Signatures: Definitions and Non-Transferability

This module defines a salted random-oracle Diffie-Hellman Strong Designated-Verifier Signature
(SDVS) scheme over a `ZMod qMod`-module `(G, g)` (following the shared-DH designated-verifier
paradigm of Jakobsson-Sako-Impagliazzo and Saeednia-Kremer-Markowitch):

* Signer key pair `(skS, pkS)` with `skS : ZMod qMod` and `pkS = skS smul g`.
* Verifier key pair `(skV, pkV)` with `skV : ZMod qMod` and `pkV = skV smul g`.
* Shared Diffie-Hellman key `dh = skS smul pkV = skV smul pkS = (skS * skV) smul g`.
* Signing under public salt `a : Salt`:
  `sign g H a skS pkV m = H (a, <skS smul g, pkV, skS smul pkV>, m)`.
* Verifier-simulated signing:
  `simSign g H a skV pkS m = H (a, <pkS, skV smul g, skV smul pkS>, m)`.
* Designated verification: `verify g H a skV pkS m sig = decide (sig = simSign g H a skV pkS m)`.

We prove exact verification correctness (`verify_sign`) and exact pointwise non-transferability
(`simSign_eq_sign`), and define the adaptive third-party EUF-CMA unforgeability, DH-slice hitting,
CDH query-extraction, and strong DVS pseudorandomness experiments and games together with their
query-count bounds (adaptive `AI-ROM` non-transferability is proved in
`CslibFrontier.Crypto.Models.AIROM.SaltedDVS.NonTransfer`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDVS.SaltedDvsSliceKey`, `Cslib.Crypto.AIROM.SaltedDVS.SaltedDVSDomain`:
  structured `(pkSigner, pkVerifier, dhKey)` slice key and RO domain
  `Salt x SaltedDvsSliceKey G x M`.
* `Cslib.Crypto.AIROM.SaltedDVS.sign`, `Cslib.Crypto.AIROM.SaltedDVS.simSign`,
  `Cslib.Crypto.AIROM.SaltedDVS.verify`: signing, designated-verifier simulation, and verification.
* `Cslib.Crypto.AIROM.SaltedDVS.SaltedDvsChallenge`, `Cslib.Crypto.AIROM.SaltedDVS.SaltedDvsQuery`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsEufExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsHitExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsExtractCDHExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsEufGame`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsHitGame`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsExtractCDHGame`: adaptive third-party EUF-CMA, DH-slice
  hitting, and query-extraction CDH experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedDVS.SaltedDvsPrfQuery`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsPrfRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsPrfIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsPrfHitExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsPrfRealGame`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsPrfIdealGame`,
  `Cslib.Crypto.AIROM.SaltedDVS.saltedDvsPrfHitGame`: adaptive third-party strong DVS
  pseudorandomness experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedDVS.simSign_eq_sign`, `Cslib.Crypto.AIROM.SaltedDVS.verify_sign`,
  `Cslib.Crypto.AIROM.SaltedDVS.verify_simSign`: exact non-transferability and verification
  correctness.
* `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsEufExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsHitExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsExtractCDHExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsPrfRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsPrfIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedDVS.isQueryBounded_saltedDvsPrfHitExperiment`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedDVS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain Records, Scheme Algorithms, Correctness, and Non-Transferability -/

/-- Structured key-slice coordinate `(pkSigner, pkVerifier, dhKey)` in the SDVS random oracle. -/
public structure SaltedDvsSliceKey (G : Type) where
  /-- Signer public key `skS smul g`. -/
  pkSigner : G
  /-- Designated verifier public key `skV smul g`. -/
  pkVerifier : G
  /-- Shared Diffie-Hellman key `skS smul pkV = skV smul pkS`. -/
  dhKey : G
  deriving DecidableEq

/-- Equivalence between `SaltedDvsSliceKey G` and `G x G x G`. -/
@[expose] public def SaltedDvsSliceKey.equivProd (G : Type) :
    SaltedDvsSliceKey G ≃ G × G × G where
  toFun k := (k.pkSigner, k.pkVerifier, k.dhKey)
  invFun := fun (pkS, pkV, dh) => ⟨pkS, pkV, dh⟩
  left_inv k := by
    cases k
    rfl
  right_inv := fun (_, _, _) => rfl

public instance SaltedDvsSliceKey.instFintype {G : Type} [Fintype G] :
    Fintype (SaltedDvsSliceKey G) :=
  Fintype.ofEquiv (G × G × G) (SaltedDvsSliceKey.equivProd G).symm

/-- Random oracle domain `Salt x SaltedDvsSliceKey G x M` for salted DH-based SDVS. -/
public abbrev SaltedDVSDomain (Salt G M : Type) : Type :=
  Salt × SaltedDvsSliceKey G × M

/-- Helper constructing the honest key-slice record for `(skS, skV)`. -/
@[expose] public def honestSliceKey {G : Type} {qMod : ℕ} [AddCommGroup G] [Module (ZMod qMod) G]
    (g : G) (skS skV : ZMod qMod) : SaltedDvsSliceKey G :=
  ⟨skS • g, skV • g, (skS * skV) • g⟩

/-- Salted DH-based SDVS signing by signer `skS` for designated verifier `pkV`. -/
@[expose] public def sign {Salt G M Tag : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G]
    (g : G) (H : SaltedDVSDomain Salt G M → Tag)
    (a : Salt) (skS : ZMod qMod) (pkV : G) (m : M) : Tag :=
  H (a, ⟨skS • g, pkV, skS • pkV⟩, m)

/-- Verifier-simulated SDVS signing by designated verifier `skV` for signer `pkS`. -/
@[expose] public def simSign {Salt G M Tag : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G]
    (g : G) (H : SaltedDVSDomain Salt G M → Tag)
    (a : Salt) (skV : ZMod qMod) (pkS : G) (m : M) : Tag :=
  H (a, ⟨pkS, skV • g, skV • pkS⟩, m)

/-- Designated verification of candidate signature `sig` on `m` using verifier secret key `skV`. -/
@[expose] public def verify {Salt G M Tag : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] [DecidableEq Tag]
    (g : G) (H : SaltedDVSDomain Salt G M → Tag)
    (a : Salt) (skV : ZMod qMod) (pkS : G) (m : M) (σ : Tag) : Bool :=
  decide (σ = simSign g H a skV pkS m)

/-- Commutativity of scalar Diffie-Hellman key agreement:
`skS smul (skV smul g) = (skS * skV) smul g`. -/
public theorem smul_smul_eq_mul_smul {G : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] (g : G) (skS skV : ZMod qMod) :
    skS • (skV • g) = (skS * skV) • g :=
  (mul_smul skS skV g).symm

/-- **Perfect Pointwise Non-Transferability.** The designated verifier holding `skV` and `pkS`
produces the exact same signature as the real signer holding `skS` and `pkV`. -/
@[simp] public theorem simSign_eq_sign {Salt G M Tag : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G]
    (g : G) (H : SaltedDVSDomain Salt G M → Tag)
    (a : Salt) (skS skV : ZMod qMod) (m : M) :
    simSign g H a skV (skS • g) m = sign g H a skS (skV • g) m := by
  have hdh : skV • (skS • g) = skS • (skV • g) := by
    rw [← mul_smul, mul_comm, mul_smul]
  simp only [simSign, sign, hdh]

/-- Querying `H` at `honestSliceKey g skS skV` equals `sign g H a skS (skV smul g) m`. -/
public theorem oracle_honestSliceKey_eq_sign {Salt G M Tag : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G]
    (g : G) (H : SaltedDVSDomain Salt G M → Tag)
    (a : Salt) (skS skV : ZMod qMod) (m : M) :
    H (a, honestSliceKey g skS skV, m) = sign g H a skS (skV • g) m := by
  simp only [honestSliceKey, sign, smul_smul_eq_mul_smul]

/-- **Exact Verification Correctness.** Every honestly generated signature passes designated
verification under `(skV, skS smul g)`. -/
@[simp] public theorem verify_sign {Salt G M Tag : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] [DecidableEq Tag]
    (g : G) (H : SaltedDVSDomain Salt G M → Tag)
    (a : Salt) (skS skV : ZMod qMod) (m : M) :
    verify g H a skV (skS • g) m (sign g H a skS (skV • g) m) = true := by
  simp only [verify, simSign_eq_sign, decide_true]

/-- **Simulator Verification Correctness.** Every verifier-simulated signature passes designated
verification. -/
@[simp] public theorem verify_simSign {Salt G M Tag : Type} {qMod : ℕ}
    [AddCommGroup G] [Module (ZMod qMod) G] [DecidableEq Tag]
    (g : G) (H : SaltedDVSDomain Salt G M → Tag)
    (a : Salt) (skV : ZMod qMod) (pkS : G) (m : M) :
    verify g H a skV pkS m (simSign g H a skV pkS m) = true := by
  simp only [verify, decide_true]

/-! ### Adversary Interfaces -/

/-- Adaptive distinguishing action: request a signature on `msg` with `nextState`, or output
a distinguishing bit `bit`. -/
public inductive SaltedDvsPrfQuery (M State : Type) where
  /-- Request a signature on `msg`, passing `nextState` to the next round. -/
  | sign (msg : M) (nextState : State)
  /-- Terminate with distinguishing bit `bit`. -/
  | guess (bit : Bool)

/-- Per-round input delivered to a third-party SDVS adversary holding neither `skS` nor `skV`. -/
public structure SaltedDvsChallenge (Salt G Tag State : Type) where
  /-- Public salt. -/
  salt : Salt
  /-- Signer public key `skS smul g`. -/
  pkSigner : G
  /-- Designated verifier public key `skV smul g`. -/
  pkVerifier : G
  /-- Previous adversary state and signature reply, if any. -/
  reply : Option (State × Tag)

/-- Adaptive EUF-CMA third-party adversary action: request a signature or submit a forgery. -/
public inductive SaltedDvsQuery (M Tag State : Type) where
  /-- Request a signature on `msg`, passing `nextState` to the next round. -/
  | sign (msg : M) (nextState : State)
  /-- Submit a candidate forgery `(msg, sig)`. -/
  | forge (msg : M) (sig : Tag)

/-- Online adversary callback for adaptive third-party EUF-CMA unforgeability. -/
public abbrev SaltedDvsOnline (Salt G M Tag State : Type) : Type :=
  SaltedDvsChallenge Salt G Tag State →
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) (SaltedDvsQuery M Tag State)

/-- `(S, T)`-`AI-ROM` adversary for adaptive third-party EUF-CMA unforgeability. -/
public abbrev SaltedDvsAdversary (Salt G M Tag State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedDVSDomain Salt G M) Tag S
    (SaltedDvsChallenge Salt G Tag State) (SaltedDvsQuery M Tag State)

/-- Online adversary callback for adaptive third-party strong DVS pseudorandomness. -/
public abbrev SaltedDvsPrfOnline (Salt G M Tag State : Type) : Type :=
  SaltedDvsChallenge Salt G Tag State →
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) (SaltedDvsPrfQuery M State)

/-- `(S, T)`-`AI-ROM` adversary for adaptive third-party strong DVS pseudorandomness. -/
public abbrev SaltedDvsPrfAdversary (Salt G M Tag State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedDVSDomain Salt G M) Tag S
    (SaltedDvsChallenge Salt G Tag State) (SaltedDvsPrfQuery M State)

/-! ### Adaptive Third-Party EUF-CMA, Hitting, CDH-Extraction, and Pseudorandomness -/

section ThirdPartyExperiments

variable {Salt G M Tag State : Type} {qMod : ℕ} [AddCommGroup G] [Module (ZMod qMod) G]

/-- Adaptive `r`-signing-query third-party EUF-CMA loop for salted DH-based SDVS. -/
@[expose] public noncomputable def saltedDvsEufLoop [DecidableEq M] [DecidableEq Tag]
    (g : G) (a : Salt) (skS skV : ZMod qMod) (B : SaltedDvsOnline Salt G M Tag State) :
    ℕ → List M → Option (State × Tag) →
      ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool
  | r, log, st => do
    match ← B ⟨a, skS • g, skV • g, st⟩ with
    | .forge m σ =>
      let σ' ← ProbOracleComp.query (a, honestSliceKey g skS skV, m)
      return decide (m ∉ log ∧ σ' = σ)
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let σ ← ProbOracleComp.query (a, honestSliceKey g skS skV, m)
        saltedDvsEufLoop g a skS skV B r' (m :: log) (some (st', σ))

/-- Blind adaptive EUF-CMA loop answering signing and verification queries from `f : M -> Tag`
without touching `skS`, `skV`, or `dh`. -/
@[expose] public noncomputable def saltedDvsBlindExecLoop [DecidableEq M] [DecidableEq Tag]
    (a : Salt) (pkS pkV : G) (f : M → Tag) (B : SaltedDvsOnline Salt G M Tag State) :
    ℕ → List M → Option (State × Tag) →
      ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool
  | r, log, st => do
    match ← B ⟨a, pkS, pkV, st⟩ with
    | .forge m σ => return decide (m ∉ log ∧ f m = σ)
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 => saltedDvsBlindExecLoop a pkS pkV f B r' (m :: log) (some (st', f m))

/-- Adaptive `r`-signing-query real strong DVS pseudorandomness loop. -/
@[expose] public noncomputable def saltedDvsPrfRealLoop
    (g : G) (a : Salt) (skS skV : ZMod qMod) (B : SaltedDvsPrfOnline Salt G M Tag State) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool
  | r, st => do
    match ← B ⟨a, skS • g, skV • g, st⟩ with
    | .guess b => return b
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let σ ← ProbOracleComp.query (a, honestSliceKey g skS skV, m)
        saltedDvsPrfRealLoop g a skS skV B r' (some (st', σ))

/-- Adaptive `r`-signing-query ideal strong DVS pseudorandomness loop using `f : M -> Tag`. -/
@[expose] public noncomputable def saltedDvsPrfIdealLoop
    (a : Salt) (pkS pkV : G) (f : M → Tag) (B : SaltedDvsPrfOnline Salt G M Tag State) :
    ℕ → Option (State × Tag) → ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool
  | r, st => do
    match ← B ⟨a, pkS, pkV, st⟩ with
    | .guess b => return b
    | .sign m st' =>
      match r with
      | 0 => return false
      | r' + 1 => saltedDvsPrfIdealLoop a pkS pkV f B r' (some (st', f m))

variable [Fintype Salt] [Nonempty Salt]

/-- Adaptive `q`-signing-query third-party EUF-CMA experiment for salted DH-based SDVS. -/
@[expose] public noncomputable def saltedDvsEufExperiment
    [DecidableEq M] [DecidableEq Tag]
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsOnline Salt G M Tag State) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  saltedDvsEufLoop g a skS skV B q [] none

/-- Adaptive DH-slice hitting experiment for EUF-CMA: simulates signing using a uniform random
function `f : M -> Tag` (without using `skS` or `skV`), logs `B`'s RO queries via `simulateState
logHandler`, and accepts iff any logged query lies on slice `(a, honestSliceKey g skS skV)`. -/
@[expose] public noncomputable def saltedDvsHitExperiment
    [DecidableEq Salt] [DecidableEq G] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsOnline Salt G M Tag State) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let f ← ProbOracleComp.sample ($ᵗ (M → Tag))
  let (_, log) ←
    (simulateState logHandler
      (saltedDvsBlindExecLoop a (skS • g) (skV • g) f B q [] none)).run []
  return log.any fun e =>
    let (qa, qk, _) := e.1
    decide (qa = a ∧ qk = honestSliceKey g skS skV)

/-- Query-extraction CDH experiment for EUF-CMA: runs `saltedDvsBlindExecLoop` with a uniform
simulated signing function `f : M -> Tag` while logging RO queries, picks a uniform index
`i : Fin ((q + 1) * T)` (when `0 < (q + 1) * T`), extracts the `dhKey` field of the `i`-th
logged query, and accepts iff it equals `(skS * skV) smul g`. Returns `false` when
`(q + 1) * T = 0`. -/
@[expose] public noncomputable def saltedDvsExtractCDHExperiment
    [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q T : ℕ)
    (B : SaltedDvsOnline Salt G M Tag State) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let f ← ProbOracleComp.sample ($ᵗ (M → Tag))
  match (q + 1) * T with
  | 0 => return false
  | Q + 1 =>
    let (_, log) ←
      (simulateState logHandler
        (saltedDvsBlindExecLoop a (skS • g) (skV • g) f B q [] none)).run []
    let i ← ProbOracleComp.sample ($ᵗ Fin (Q + 1))
    let dhGuess := (log.map fun ⟨⟨_, qk, _⟩, _⟩ => qk.dhKey).getD i.val 0
    return decide (dhGuess = (skS * skV) • g)

/-- Real adaptive `q`-signing-query strong DVS pseudorandomness experiment. -/
@[expose] public noncomputable def saltedDvsPrfRealExperiment
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsPrfOnline Salt G M Tag State) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  saltedDvsPrfRealLoop g a skS skV B q none

/-- Ideal adaptive `q`-signing-query strong DVS pseudorandomness experiment (signing oracle
replaced by an independent uniform random function `f : M -> Tag`). -/
@[expose] public noncomputable def saltedDvsPrfIdealExperiment
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsPrfOnline Salt G M Tag State) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let f ← ProbOracleComp.sample ($ᵗ (M → Tag))
  saltedDvsPrfIdealLoop a (skS • g) (skV • g) f B q none

/-- Adaptive DH-slice hitting experiment for strong DVS pseudorandomness. -/
@[expose] public noncomputable def saltedDvsPrfHitExperiment
    [DecidableEq Salt] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (B : SaltedDvsPrfOnline Salt G M Tag State) :
    ProbOracleComp (fun _ : SaltedDVSDomain Salt G M => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let skV ← ProbOracleComp.sample ($ᵗ ZMod qMod)
  let f ← ProbOracleComp.sample ($ᵗ (M → Tag))
  let (_, log) ←
    (simulateState logHandler
      (saltedDvsPrfIdealLoop a (skS • g) (skV • g) f B q none)).run []
  return log.any fun e =>
    let (qa, qk, _) := e.1
    decide (qa = a ∧ qk = honestSliceKey g skS skV)

section Games

variable [DecidableEq Salt] [Fintype G] [DecidableEq G]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]

/-- `AI-ROM` third-party adaptive EUF-CMA game for salted DH-based SDVS. -/
@[expose] public noncomputable def saltedDvsEufGame [DecidableEq Tag] {S : ℕ}
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsAdversary Salt G M Tag State S) : Game :=
  airomGame (saltedDvsEufExperiment qMod g q) A

/-- `AI-ROM` adaptive DH-slice hitting game for EUF-CMA. -/
@[expose] public noncomputable def saltedDvsHitGame [DecidableEq Tag] {S : ℕ}
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsAdversary Salt G M Tag State S) : Game :=
  airomGame (saltedDvsHitExperiment qMod g q) A

/-- `AI-ROM` query-extraction CDH game for EUF-CMA. -/
@[expose] public noncomputable def saltedDvsExtractCDHGame [DecidableEq Tag] {S : ℕ}
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q T : ℕ)
    (A : SaltedDvsAdversary Salt G M Tag State S) : Game :=
  airomGame (saltedDvsExtractCDHExperiment qMod g q T) A

/-- `AI-ROM` real strong DVS pseudorandomness game. -/
@[expose] public noncomputable def saltedDvsPrfRealGame {S : ℕ}
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsPrfAdversary Salt G M Tag State S) : Game :=
  airomGame (saltedDvsPrfRealExperiment qMod g q) A

/-- `AI-ROM` ideal strong DVS pseudorandomness game. -/
@[expose] public noncomputable def saltedDvsPrfIdealGame {S : ℕ}
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsPrfAdversary Salt G M Tag State S) : Game :=
  airomGame (saltedDvsPrfIdealExperiment qMod g q) A

/-- `AI-ROM` adaptive DH-slice hitting game for strong DVS pseudorandomness. -/
@[expose] public noncomputable def saltedDvsPrfHitGame {S : ℕ}
    (qMod : ℕ) [NeZero qMod] [Module (ZMod qMod) G] (g : G) (q : ℕ)
    (A : SaltedDvsPrfAdversary Salt G M Tag State S) : Game :=
  airomGame (saltedDvsPrfHitExperiment qMod g q) A

end Games

/-! ### Query Bounds -/

section QueryBounds

omit [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_saltedDvsEufLoop [DecidableEq M] [DecidableEq Tag] {T : ℕ}
    (g : G) (a : Salt) (skS skV : ZMod qMod)
    {B : SaltedDvsOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      (saltedDvsEufLoop g a skS skV B r log st).IsQueryBounded ((r + 1) * (T + 1))
  | 0, log, st => by
    unfold saltedDvsEufLoop
    refine ((hB _).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | forge m _ => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    | sign _ _ => exact .pure false 1
  | r' + 1, log, st => by
    unfold saltedDvsEufLoop
    have heq : T + (1 + (r' + 1) * (T + 1)) = (r' + 2) * (T + 1) := by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge m _ => exact ((IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
    | sign m st' =>
      exact (IsQueryBounded.query _).bind fun σ =>
        isQueryBounded_saltedDvsEufLoop g a skS skV hB r' (m :: log) (some (st', σ))

omit [Fintype Salt] [Nonempty Salt] [AddCommGroup G] [Module (ZMod qMod) G] in
/-- Query bound for `saltedDvsBlindExecLoop`: at most `(r + 1) * T` RO queries. -/
public theorem isQueryBounded_saltedDvsBlindExecLoop [DecidableEq M] [DecidableEq Tag] {T : ℕ}
    (a : Salt) (pkS pkV : G) (f : M → Tag)
    {B : SaltedDvsOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      (saltedDvsBlindExecLoop a pkS pkV f B r log st).IsQueryBounded ((r + 1) * T)
  | 0, log, st => by
    unfold saltedDvsBlindExecLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | sign _ _ => exact .pure _ 0
    | forge _ _ => exact .pure _ 0
  | r' + 1, log, st => by
    unfold saltedDvsBlindExecLoop
    have heq : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB _).bind (m := (r' + 1) * T) fun resp => ?_).mono heq.le
    cases resp with
    | forge _ _ => exact .pure _ _
    | sign m st' =>
      exact isQueryBounded_saltedDvsBlindExecLoop a pkS pkV f hB r' (m :: log) (some (st', f m))

omit [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_saltedDvsPrfRealLoop {T : ℕ}
    (g : G) (a : Salt) (skS skV : ZMod qMod)
    {B : SaltedDvsPrfOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (saltedDvsPrfRealLoop g a skS skV B r st).IsQueryBounded ((r + 1) * T + r)
  | 0, st => by
    unfold saltedDvsPrfRealLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | sign _ _ => exact .pure _ 0
    | guess _ => exact .pure _ 0
  | r' + 1, st => by
    unfold saltedDvsPrfRealLoop
    have heq : T + (1 + ((r' + 1) * T + r')) = (r' + 2) * T + (r' + 1) := by ring
    refine ((hB _).bind (m := 1 + ((r' + 1) * T + r')) fun resp => ?_).mono heq.le
    cases resp with
    | guess b => exact .pure b _
    | sign m st' =>
      exact (IsQueryBounded.query _).bind fun σ =>
        isQueryBounded_saltedDvsPrfRealLoop g a skS skV hB r' (some (st', σ))

omit [Fintype Salt] [Nonempty Salt] [AddCommGroup G] [Module (ZMod qMod) G] in
/-- Query bound for `saltedDvsPrfIdealLoop`: at most `(r + 1) * T` RO queries. -/
public theorem isQueryBounded_saltedDvsPrfIdealLoop {T : ℕ}
    (a : Salt) (pkS pkV : G) (f : M → Tag)
    {B : SaltedDvsPrfOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (saltedDvsPrfIdealLoop a pkS pkV f B r st).IsQueryBounded ((r + 1) * T)
  | 0, st => by
    unfold saltedDvsPrfIdealLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | sign _ _ => exact .pure _ 0
    | guess _ => exact .pure _ 0
  | r' + 1, st => by
    unfold saltedDvsPrfIdealLoop
    have heq : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB _).bind (m := (r' + 1) * T) fun resp => ?_).mono heq.le
    cases resp with
    | guess b => exact .pure b _
    | sign m st' =>
      exact isQueryBounded_saltedDvsPrfIdealLoop a pkS pkV f hB r' (some (st', f m))

variable [NeZero qMod]

/-- `saltedDvsEufExperiment` lifts a per-round `T`-query adversary to `((q + 1) * (T + 1))`
queries. -/
public theorem isQueryBounded_saltedDvsEufExperiment [DecidableEq M] [DecidableEq Tag] {q T : ℕ}
    (g : G) {B : SaltedDvsOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDvsEufExperiment qMod g q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedDvsEufExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skV =>
        isQueryBounded_saltedDvsEufLoop g a skS skV hB q [] none

/-- `saltedDvsHitExperiment` lifts a per-round `T`-query adversary to `((q + 1) * T)` queries. -/
public theorem isQueryBounded_saltedDvsHitExperiment
    [DecidableEq Salt] [DecidableEq G] [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] {q T : ℕ}
    (g : G) {B : SaltedDvsOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDvsHitExperiment qMod g q B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedDvsHitExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skV =>
        (IsQueryBounded.sample ($ᵗ (M → Tag))).bind fun f =>
          (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
            (isQueryBounded_saltedDvsBlindExecLoop a (skS • g) (skV • g) f hB q [] none) []).bind
            (m := 0) fun _ => .pure _ 0

/-- `saltedDvsExtractCDHExperiment` lifts a per-round `T`-query adversary to `((q + 1) * T)`
queries. -/
public theorem isQueryBounded_saltedDvsExtractCDHExperiment
    [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {q T : ℕ} (g : G) {B : SaltedDvsOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDvsExtractCDHExperiment qMod g q T B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedDvsExtractCDHExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := (q + 1) * T) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod qMod)).bind (m := (q + 1) * T) fun skS =>
      ((IsQueryBounded.sample ($ᵗ ZMod qMod)).bind (m := (q + 1) * T) fun skV =>
        ((IsQueryBounded.sample ($ᵗ (M → Tag))).bind (m := (q + 1) * T) fun f => ?_).mono
          (by simp)).mono (by simp)).mono (by simp)).mono (by simp)
  cases hQ : (q + 1) * T with
  | zero => exact .pure false 0
  | succ Q =>
    have hloop := isQueryBounded_saltedDvsBlindExecLoop a (skS • g) (skV • g) f hB q [] none
    rw [hQ] at hloop
    exact ((simulateState_isQueryBounded logHandler isQueryBounded_logHandler hloop []).bind
      (m := 0) fun _ =>
        ((IsQueryBounded.sample ($ᵗ Fin (Q + 1))).bind (m := 0) fun _ => .pure _ 0).mono
          (by simp)).mono (by simp)

/-- `saltedDvsPrfRealExperiment` lifts a per-round `T`-query adversary to `((q + 1) * T + q)`
queries. -/
public theorem isQueryBounded_saltedDvsPrfRealExperiment {q T : ℕ}
    (g : G) {B : SaltedDvsPrfOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDvsPrfRealExperiment qMod g q B).IsQueryBounded ((q + 1) * T + q) := by
  unfold saltedDvsPrfRealExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skV =>
        isQueryBounded_saltedDvsPrfRealLoop g a skS skV hB q none

/-- `saltedDvsPrfIdealExperiment` lifts a per-round `T`-query adversary to `((q + 1) * T)` queries.
-/
public theorem isQueryBounded_saltedDvsPrfIdealExperiment
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] {q T : ℕ}
    (g : G) {B : SaltedDvsPrfOnline Salt G M Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDvsPrfIdealExperiment qMod g q B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedDvsPrfIdealExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skV =>
        (IsQueryBounded.sample ($ᵗ (M → Tag))).bind fun f =>
          isQueryBounded_saltedDvsPrfIdealLoop a (skS • g) (skV • g) f hB q none

/-- `saltedDvsPrfHitExperiment` lifts a per-round `T`-query adversary to `((q + 1) * T)` queries. -/
public theorem isQueryBounded_saltedDvsPrfHitExperiment
    [DecidableEq Salt] [DecidableEq G] [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]
    {q T : ℕ} (g : G) {B : SaltedDvsPrfOnline Salt G M Tag State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDvsPrfHitExperiment qMod g q B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedDvsPrfHitExperiment
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod qMod)).bind fun skV =>
        (IsQueryBounded.sample ($ᵗ (M → Tag))).bind fun f =>
          (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
            (isQueryBounded_saltedDvsPrfIdealLoop a (skS • g) (skV • g) f hB q none) []).bind
            (m := 0) fun _ => .pure _ 0

end QueryBounds

end ThirdPartyExperiments

end Cslib.Crypto.AIROM.SaltedDVS
