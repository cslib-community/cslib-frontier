/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
import Mathlib.Tactic.NormNum.Prime

/-!
# Salted Random-Oracle PoP-BLS Multi-Signatures: Definitions and Correctness

Core types, PoP generation/verification, partial signing, key and signature aggregation, exact
completeness, aggregation robustness, signature and PoP uniqueness, adaptive `q`-signing-query
`EUF-CMA` and key-only `EUF-KOA` multi-signature games (with and without PoP verification), query
bounds, and trapdoor-free Bellare-Rogaway co-CDH target games for Ristenpart-Yilek / BDN-style
salted proof-of-possession BLS multi-signatures.

The single salted random oracle `H : Salt x (M + G1) -> G0` domain-separates message hashes
`H(a, Sum.inl m)` from proof-of-possession hashes `H(a, Sum.inr pk)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPSig`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPChallenge`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPKoaChallenge`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPQuery`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPOnline`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPAdversary`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPKoaOnline`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.SaltedBLSPoPKoaAdversary`: domain records and adversary types.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPPopGen`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPPopVerify`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPSign`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPAggPK`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPAggSig`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerify`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerifyWithPoP`: scheme algorithms.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.checkPoPs`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.blsMultiSigLoop`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPExp`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPGame`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPKoaExp`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPKoaGame`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.naiveBLSMultiSigExp`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.naiveBLSMultiSigGame`: multi-signature experiments and `AI-ROM`
  games (with and without PoP verification).
* `Cslib.Crypto.AIROM.SaltedBLSPoP.sumPopInv`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPPlantOracle`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPSimLoop`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPCDHGame`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPKoaCDHGame`: trapdoor-free Bellare-Rogaway co-CDH
  target games receiving only `(pk0, pk1, y) = (sk * g0, sk * g1, y)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPPopVerify_popGen`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerify_aggSig`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerifyWithPoP_aggSig`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPVerify_aggSig_of_verify`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoP_unique`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.saltedBLSPoPPop_unique`: completeness, robustness, and
  uniqueness.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_saltedBLSPoPExp`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_saltedBLSPoPKoaExp`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.isQueryBounded_naiveBLSMultiSigExp`: experiment query bounds.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.succProbability_saltedBLSPoPCDHGame_const`,
  `Cslib.Crypto.AIROM.SaltedBLSPoP.succProbability_saltedBLSPoPKoaCDHGame_const`: trapdoor-free
  constant-adversary sanity checks (`1 / |G0|` for any nonzero guess `w0`).
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH

/-! ### Domain Records and Adversary Interfaces -/

/-- A salted PoP-BLS multi-signature carrying public salt `salt` and aggregate element `elem`. -/
public structure SaltedBLSPoPSig (Salt G₀ : Type) where
  /-- Public per-key salt bound to the signature. -/
  salt : Salt
  /-- Aggregate BLS signature element in `G0`. -/
  elem : G₀
  deriving DecidableEq

/-- Per-round input delivered to an adaptive `EUF-CMA` PoP-BLS multi-signature adversary: honest
public key `pk`, honest proof of possession `pop`, public salt `salt`, and optional previous
`(state, partialSig)` reply. -/
public structure SaltedBLSPoPChallenge (G₁ Salt G₀ State : Type) where
  /-- Honest signer public key `sk * g1` in `G1`. -/
  pk : G₁
  /-- Honest signer proof of possession `sk * H(salt, Sum.inr pk)` in `G0`. -/
  pop : G₀
  /-- Public per-key salt. -/
  salt : Salt
  /-- Adversary state and partial signature returned from the previous signing query, if any. -/
  reply : Option (State × G₀)

/-- Input delivered to a key-only (`EUF-KOA`, zero signing queries) PoP-BLS adversary. -/
public structure SaltedBLSPoPKoaChallenge (G₁ Salt G₀ : Type) where
  /-- Honest signer public key `sk * g1` in `G1`. -/
  pk : G₁
  /-- Honest signer proof of possession `sk * H(salt, Sum.inr pk)` in `G0`. -/
  pop : G₀
  /-- Public per-key salt. -/
  salt : Salt

/-- Adaptive `EUF-CMA` PoP-BLS adversary action: either request the honest signer's partial
signature on `msg` carrying `nextState`, or submit a multi-signature forgery
`(msg, signers, sig, pops)`. -/
public inductive SaltedBLSPoPQuery (M G₁ Salt G₀ State : Type) where
  /-- Request the honest signer's partial signature on `msg`, passing `nextState`. -/
  | sign (msg : M) (nextState : State)
  /-- Submit a candidate multi-signature forgery `(msg, signers, sig, pops)`. -/
  | forge (msg : M) (signers : List G₁) (sig : SaltedBLSPoPSig Salt G₀) (pops : G₁ → G₀)

/-- Online adaptive `EUF-CMA` PoP-BLS adversary callback. -/
public abbrev SaltedBLSPoPOnline (M G₁ Salt G₀ State : Type) : Type :=
  SaltedBLSPoPChallenge G₁ Salt G₀ State →
    ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) (SaltedBLSPoPQuery M G₁ Salt G₀ State)

/-- `(S, T)`-`AI-ROM` adaptive `EUF-CMA` PoP-BLS adversary. -/
public abbrev SaltedBLSPoPAdversary (M G₁ Salt G₀ State : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × (M ⊕ G₁)) G₀ S (SaltedBLSPoPChallenge G₁ Salt G₀ State)
    (SaltedBLSPoPQuery M G₁ Salt G₀ State)

/-- Online key-only (`EUF-KOA`) PoP-BLS adversary callback. -/
public abbrev SaltedBLSPoPKoaOnline (M G₁ Salt G₀ : Type) : Type :=
  SaltedBLSPoPKoaChallenge G₁ Salt G₀ →
    ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀)
      (M × List G₁ × SaltedBLSPoPSig Salt G₀ × (G₁ → G₀))

/-- `(S, T)`-`AI-ROM` key-only (`EUF-KOA`) PoP-BLS adversary. -/
public abbrev SaltedBLSPoPKoaAdversary (M G₁ Salt G₀ : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × (M ⊕ G₁)) G₀ S (SaltedBLSPoPKoaChallenge G₁ Salt G₀)
    (M × List G₁ × SaltedBLSPoPSig Salt G₀ × (G₁ → G₀))

/-! ### Scheme Algorithms, Correctness, Robustness, and Uniqueness -/

section Scheme

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Generate a salted domain-separated proof of possession `sk * H(a, Sum.inr pk)`. -/
@[expose] public def saltedBLSPoPPopGen (H : Salt × (M ⊕ G₁) → G₀) (sk : F)
    (a : Salt) (pk : G₁) : G₀ :=
  sk • H (a, Sum.inr pk)

/-- Verify a proof of possession `pi` for public key `pk` under salt `a`: accepts iff
`pair pi g1 = pair (H(a, Sum.inr pk)) pk`. -/
@[expose] public def saltedBLSPoPPopVerify [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × (M ⊕ G₁) → G₀)
    (a : Salt) (pk : G₁) (pi : G₀) : Bool :=
  decide (pair pi g₁ = pair (H (a, Sum.inr pk)) pk)

/-- Generate a salted BLS partial signature `sk * H(a, Sum.inl m)`. -/
@[expose] public def saltedBLSPoPSign (H : Salt × (M ⊕ G₁) → G₀) (sk : F)
    (a : Salt) (m : M) : G₀ :=
  sk • H (a, Sum.inl m)

/-- Aggregate a list of signer public keys in `G1`. -/
@[expose] public def saltedBLSPoPAggPK (pks : List G₁) : G₁ :=
  pks.sum

/-- Aggregate a list of partial BLS signatures in `G0` under public salt `a`. -/
@[expose] public def saltedBLSPoPAggSig (a : Salt) (sigs : List G₀) : SaltedBLSPoPSig Salt G₀ :=
  ⟨a, sigs.sum⟩

/-- Verify a multi-signature `sig` on `m` under salt `a` and aggregated public key `pks.sum`,
without checking proofs of possession. -/
@[expose] public def saltedBLSPoPVerify [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × (M ⊕ G₁) → G₀)
    (a : Salt) (pks : List G₁) (m : M) (sig : SaltedBLSPoPSig Salt G₀) : Bool :=
  decide (sig.salt = a ∧ pair sig.elem g₁ = pair (H (a, Sum.inl m)) (saltedBLSPoPAggPK pks))

/-- Full PoP-BLS multi-signature verification: checks distinct signers (`pks.Nodup`),
multi-signature pairing equation, and `saltedBLSPoPPopVerify` for every signer public key `pk` in
`pks`. -/
@[expose] public def saltedBLSPoPVerifyWithPoP [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × (M ⊕ G₁) → G₀)
    (a : Salt) (pks : List G₁) (pops : G₁ → G₀) (m : M) (sig : SaltedBLSPoPSig Salt G₀) : Bool :=
  decide pks.Nodup && saltedBLSPoPVerify pair g₁ H a pks m sig &&
    pks.all (fun pk => saltedBLSPoPPopVerify pair g₁ H a pk (pops pk))

/-- Exact PoP generation and verification correctness. -/
@[simp] public theorem saltedBLSPoPPopVerify_popGen [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × (M ⊕ G₁) → G₀)
    (sk : F) (a : Salt) :
    saltedBLSPoPPopVerify pair g₁ H a (sk • g₁) (saltedBLSPoPPopGen H sk a (sk • g₁)) = true := by
  rw [saltedBLSPoPPopVerify, saltedBLSPoPPopGen, decide_eq_true_eq, map_smul,
    LinearMap.smul_apply, map_smul]

/-- **Unconditional Aggregation Robustness.** If each `(pk, sigma)` pair satisfies the single-user
BLS verification equation under `(a, m)`, their aggregate verifies under `saltedBLSPoPAggPK`. -/
public theorem saltedBLSPoPVerify_aggSig_of_verify [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × (M ⊕ G₁) → G₀)
    (a : Salt) (m : M) (entries : List (G₁ × G₀))
    (hver : ∀ e ∈ entries, pair e.2 g₁ = pair (H (a, Sum.inl m)) e.1) :
    saltedBLSPoPVerify pair g₁ H a (entries.map Prod.fst) m
      (saltedBLSPoPAggSig a (entries.map Prod.snd)) = true := by
  simp only [saltedBLSPoPVerify, saltedBLSPoPAggPK, saltedBLSPoPAggSig, decide_eq_true_eq, true_and]
  induction entries with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [hver hd List.mem_cons_self, ih fun e he => hver e (List.mem_cons_of_mem hd he)]

/-- **Exact Multi-Signature Aggregation and Verification Correctness.** Aggregating honest partial
signatures for any list of secret keys `sks` verifies under the corresponding aggregated public
keys `sks.map (fun sk => sk * g1)`. -/
public theorem saltedBLSPoPVerify_aggSig [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × (M ⊕ G₁) → G₀)
    (a : Salt) (m : M) (sks : List F) :
    saltedBLSPoPVerify pair g₁ H a (sks.map (· • g₁)) m
      (saltedBLSPoPAggSig a (sks.map fun sk => saltedBLSPoPSign H sk a m)) = true := by
  have h := saltedBLSPoPVerify_aggSig_of_verify pair g₁ H a m
    (sks.map fun sk => (sk • g₁, saltedBLSPoPSign H sk a m)) (by
      intro e he
      rcases List.mem_map.mp he with ⟨sk, _, rfl⟩
      rw [saltedBLSPoPSign, map_smul, LinearMap.smul_apply, map_smul])
  simpa only [List.map_map, Function.comp_def] using h

/-- **Exact PoP-BLS Multi-Signature Correctness.** For any list of secret keys `sks` yielding
distinct public keys and any PoP map agreeing with `saltedBLSPoPPopGen` on each signer, aggregating
honest partial signatures passes `saltedBLSPoPVerifyWithPoP`. -/
public theorem saltedBLSPoPVerifyWithPoP_aggSig [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (H : Salt × (M ⊕ G₁) → G₀)
    (a : Salt) (m : M) (sks : List F) (pops : G₁ → G₀)
    (hnodup : (sks.map (· • g₁)).Nodup)
    (hpops : ∀ sk ∈ sks, pops (sk • g₁) = saltedBLSPoPPopGen H sk a (sk • g₁)) :
    saltedBLSPoPVerifyWithPoP pair g₁ H a (sks.map (· • g₁)) pops m
      (saltedBLSPoPAggSig a (sks.map fun sk => saltedBLSPoPSign H sk a m)) = true := by
  simp only [saltedBLSPoPVerifyWithPoP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hnodup, saltedBLSPoPVerify_aggSig pair g₁ H a m sks⟩, ?_⟩
  intro pk hpk
  rcases List.mem_map.mp hpk with ⟨sk, hsk, rfl⟩
  rw [hpops sk hsk]
  exact saltedBLSPoPPopVerify_popGen pair g₁ H sk a

/-- **Multi-Signature Uniqueness.** When `sigma |-> pair sigma g1` is injective, at most one
aggregate signature element verifies for any `(a, pks, m)`. -/
public theorem saltedBLSPoP_unique [DecidableEq Salt] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (H : Salt × (M ⊕ G₁) → G₀) (a : Salt) (pks : List G₁) (m : M)
    {sig₁ sig₂ : SaltedBLSPoPSig Salt G₀}
    (h₁ : saltedBLSPoPVerify pair g₁ H a pks m sig₁ = true)
    (h₂ : saltedBLSPoPVerify pair g₁ H a pks m sig₂ = true) :
    sig₁ = sig₂ := by
  simp only [saltedBLSPoPVerify, decide_eq_true_eq] at h₁ h₂
  cases sig₁
  cases sig₂
  simp only at h₁ h₂
  exact congrArg₂ SaltedBLSPoPSig.mk (h₁.1.trans h₂.1.symm)
    (hpair (h₁.2.trans h₂.2.symm))

/-- **PoP Uniqueness.** When `sigma |-> pair sigma g1` is injective, at most one proof of
possession verifies for any `(a, pk)`. -/
public theorem saltedBLSPoPPop_unique [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (H : Salt × (M ⊕ G₁) → G₀) (a : Salt) (pk : G₁) {pi₁ pi₂ : G₀}
    (h₁ : saltedBLSPoPPopVerify pair g₁ H a pk pi₁ = true)
    (h₂ : saltedBLSPoPPopVerify pair g₁ H a pk pi₂ = true) :
    pi₁ = pi₂ := by
  simp only [saltedBLSPoPPopVerify, decide_eq_true_eq] at h₁ h₂
  exact hpair (h₁.trans h₂.symm)

end Scheme

/-! ### Multi-Signature `EUF-CMA`, `EUF-KOA`, and Naive (No-PoP) Games -/

section Experiments

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Query `H(a, Sum.inr pk)` for each cosigner public key `pk` in `pks` and verify `pops pk`. -/
@[expose] public def checkPoPs [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pops : G₁ → G₀) :
    List G₁ → ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) Bool
  | [] => pure true
  | pk :: rest => do
    let h ← ProbOracleComp.query (a, Sum.inr pk)
    let restOk ← checkPoPs pair g₁ a pops rest
    return decide (pair (pops pk) g₁ = pair h pk) && restOk

/-- `checkPoPs` issues exactly `pks.length` random-oracle queries. -/
public theorem isQueryBounded_checkPoPs [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pops : G₁ → G₀) :
    ∀ pks : List G₁, (checkPoPs (M := M) pair g₁ a pops pks).IsQueryBounded pks.length
  | [] => .pure true 0
  | pk :: rest => by
    unfold checkPoPs
    refine ((IsQueryBounded.query (a, Sum.inr pk)).bind fun _ =>
      (isQueryBounded_checkPoPs pair g₁ a pops rest).bind (m := 0) fun _ => .pure _ 0).mono ?_
    simp only [List.length_cons]
    omega

/-- Adaptive `rem`-signing-query multi-signature `EUF-CMA` loop under secret key `sk` and public
salt `a`, with at most `k` cosigners besides `pk = sk * g1`. When `requirePoP = true`, every
cosigner in `signers.erase pk` must pass `checkPoPs`; when `requirePoP = false`, PoPs are not
checked (modeling naive BLS multi-signatures vulnerable to rogue-key attacks). -/
@[expose] public noncomputable def blsMultiSigLoop [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ]
    (requirePoP : Bool) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (k : ℕ) (sk : F) (a : Salt) (popStar : G₀)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ℕ → List M → Option (State × G₀) → ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) Bool
  | rem, log, st => do
    let pk := sk • g₁
    match ← B ⟨pk, popStar, a, st⟩ with
    | .forge m signers sig pops =>
      let y ← ProbOracleComp.query (a, Sum.inl m)
      let baseOk := decide (m ∉ log ∧ sig.salt = a ∧ pk ∈ signers ∧ signers.Nodup ∧
        signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair y signers.sum)
      if baseOk && requirePoP then checkPoPs pair g₁ a pops (signers.erase pk)
      else return baseOk
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let y ← ProbOracleComp.query (a, Sum.inl m)
        blsMultiSigLoop requirePoP pair g₁ k sk a popStar B rem' (m :: log) (some (st', sk • y))

/-- Adaptive `q`-signing-query PoP-BLS multi-signature `EUF-CMA` experiment with at most `k`
cosigners besides the honest signer. -/
@[expose] public noncomputable def saltedBLSPoPExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k q : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let hStar ← ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁))
  blsMultiSigLoop true pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none

/-- The `AI-ROM` adaptive `q`-signing-query PoP-BLS multi-signature `EUF-CMA` game. -/
@[expose] public noncomputable def saltedBLSPoPGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [DecidableEq Gₜ] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k q : ℕ)
    (A : SaltedBLSPoPAdversary M G₁ Salt G₀ State S) : Game :=
  airomGame (saltedBLSPoPExp pair g₁ k q) A

/-- Key-only (`EUF-KOA`, zero signing queries) PoP-BLS multi-signature experiment with at most `k`
cosigners besides the honest signer. -/
@[expose] public noncomputable def saltedBLSPoPKoaExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (B : SaltedBLSPoPKoaOnline M G₁ Salt G₀) :
    ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) Bool :=
  saltedBLSPoPExp (State := Unit) pair g₁ k 0 fun c => do
    let (m, signers, sig, pops) ← B ⟨c.pk, c.pop, c.salt⟩
    return .forge m signers sig pops

/-- The `AI-ROM` key-only (`EUF-KOA`) PoP-BLS multi-signature game. -/
@[expose] public noncomputable def saltedBLSPoPKoaGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [DecidableEq Gₜ] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ)
    (A : SaltedBLSPoPKoaAdversary M G₁ Salt G₀ S) : Game :=
  airomGame (saltedBLSPoPKoaExp pair g₁ k) A

/-- Naive (no-PoP) BLS multi-signature `EUF-CMA` experiment: identical to `saltedBLSPoPExp` except
cosigner proofs of possession are not verified (so rogue-key attacks succeed even with salting). -/
@[expose] public noncomputable def naiveBLSMultiSigExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k q : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let hStar ← ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁))
  blsMultiSigLoop false pair g₁ k (sk : F) a ((sk : F) • hStar) B q [] none

/-- The `AI-ROM` naive (no-PoP) BLS multi-signature `EUF-CMA` game. -/
@[expose] public noncomputable def naiveBLSMultiSigGame [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [Fintype G₁] [DecidableEq G₁] [DecidableEq Gₜ] {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k q : ℕ)
    (A : SaltedBLSPoPAdversary M G₁ Salt G₀ State S) : Game :=
  airomGame (naiveBLSMultiSigExp pair g₁ k q) A

omit [AddCommGroup G₁] in
private theorem erase_length_le_of_mem_length_le [DecidableEq G₁] {pk : G₁} {signers : List G₁}
    {k : ℕ} (hmem : pk ∈ signers) (hlen : signers.length ≤ k + 1) :
    (signers.erase pk).length ≤ k := by
  have heq : (signers.erase pk).length = signers.length - 1 := List.length_erase_of_mem hmem
  omega

private theorem isQueryBounded_forgeBranch [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ]
    (requirePoP : Bool) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (k : ℕ) (pk : G₁) (a : Salt) (log : List M) (m : M) (signers : List G₁)
    (sig : SaltedBLSPoPSig Salt G₀) (pops : G₁ → G₀) :
    (ProbOracleComp.query (a, Sum.inl m) >>= fun y =>
      let baseOk := decide (m ∉ log ∧ sig.salt = a ∧ pk ∈ signers ∧ signers.Nodup ∧
        signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair y signers.sum)
      if baseOk && requirePoP then checkPoPs pair g₁ a pops (signers.erase pk)
      else pure baseOk).IsQueryBounded (1 + k) := by
  refine (IsQueryBounded.query (a, Sum.inl m)).bind fun y => ?_
  by_cases hcond : decide (m ∉ log ∧ sig.salt = a ∧ pk ∈ signers ∧ signers.Nodup ∧
      signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair y signers.sum) && requirePoP
  · rw [ite_eq_left hcond]
    have hbase : m ∉ log ∧ sig.salt = a ∧ pk ∈ signers ∧ signers.Nodup ∧
        signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair y signers.sum := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using (Bool.and_eq_true _ _ |>.mp hcond).1
    exact (isQueryBounded_checkPoPs pair g₁ a pops (signers.erase pk)).mono
      (erase_length_le_of_mem_length_le hbase.2.2.1 hbase.2.2.2.2.1)
  · rw [ite_eq_right hcond]
    exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le k)

private theorem isQueryBounded_blsMultiSigLoop [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ] {T : ℕ}
    (requirePoP : Bool) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (k : ℕ) (sk : F) (a : Salt) (popStar : G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      (blsMultiSigLoop requirePoP pair g₁ k sk a popStar B rem log st).IsQueryBounded
        ((rem + 1) * (T + 1) + k)
  | 0, log, st => by
    unfold blsMultiSigLoop
    refine ((hB _).bind (m := 1 + k) fun resp => ?_).mono (by omega)
    cases resp with
    | forge m signers sig pops =>
      exact isQueryBounded_forgeBranch requirePoP pair g₁ k (sk • g₁) a log m signers sig pops
    | sign _ _ => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  | rem' + 1, log, st => by
    unfold blsMultiSigLoop
    refine ((hB _).bind (m := 1 + ((rem' + 1) * (T + 1) + k)) fun resp => ?_).mono (by
      have heq : T + (1 + ((rem' + 1) * (T + 1) + k)) = (rem' + 2) * (T + 1) + k := by ring
      exact heq.le)
    cases resp with
    | forge m signers sig pops =>
      exact (isQueryBounded_forgeBranch requirePoP pair g₁ k (sk • g₁) a log m signers sig
        pops).mono (by omega)
    | sign m st' =>
      exact (IsQueryBounded.query (a, Sum.inl m)).bind fun y =>
        isQueryBounded_blsMultiSigLoop requirePoP pair g₁ k sk a popStar hB rem' (m :: log)
          (some (st', sk • y))

private theorem isQueryBounded_blsMultiSigExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ] {k q T : ℕ}
    (requirePoP : Bool) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ((ProbOracleComp.sample ($ᵗ Fˣ) >>= fun sk =>
        ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
          ProbOracleComp.query (a, Sum.inr ((sk : F) • g₁)) >>= fun hStar =>
            blsMultiSigLoop requirePoP pair g₁ k (sk : F) a ((sk : F) • hStar) B q []
              none)).IsQueryBounded ((q + 1) * (T + 1) + k + 1) := by
  simpa [add_comm, add_left_comm, add_assoc] using
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        (IsQueryBounded.query (a, Sum.inr ((sk : F) • g₁))).bind fun hStar =>
          isQueryBounded_blsMultiSigLoop requirePoP pair g₁ k (sk : F) a ((sk : F) • hStar) hB q
            [] none

/-- `saltedBLSPoPExp` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1) + k + 1)`-
query experiment (accounting for the initial honest PoP query). -/
public theorem isQueryBounded_saltedBLSPoPExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ] {k q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedBLSPoPExp pair g₁ k q B).IsQueryBounded ((q + 1) * (T + 1) + k + 1) :=
  isQueryBounded_blsMultiSigExp true pair g₁ hB

/-- `saltedBLSPoPKoaExp` lifts a `T`-query key-only adversary to a `(T + k + 2)`-query experiment.
-/
public theorem isQueryBounded_saltedBLSPoPKoaExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ] {k T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedBLSPoPKoaOnline M G₁ Salt G₀} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedBLSPoPKoaExp pair g₁ k B).IsQueryBounded (T + k + 2) := by
  have hB' : ∀ c : SaltedBLSPoPChallenge G₁ Salt G₀ Unit,
      (do
        let __x ← B { pk := c.pk, pop := c.pop, salt := c.salt }
        pure (SaltedBLSPoPQuery.forge (State := Unit) __x.1 __x.2.1 __x.2.2.1
          __x.2.2.2)).IsQueryBounded T := fun c => by
    have h := (hB ⟨c.pk, c.pop, c.salt⟩).bind (m := 0) fun __x =>
      OracleComp.IsCostBounded.pure
        (SaltedBLSPoPQuery.forge (State := Unit) __x.1 __x.2.1 __x.2.2.1 __x.2.2.2) 0
    exact h.mono (Nat.add_zero T).le
  simpa only [saltedBLSPoPKoaExp] using
    (isQueryBounded_saltedBLSPoPExp pair g₁ (k := k) (q := 0) hB').mono (by omega)

/-- `naiveBLSMultiSigExp` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1) + k + 1)`-
query experiment. -/
public theorem isQueryBounded_naiveBLSMultiSigExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ] {k q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (naiveBLSMultiSigExp pair g₁ k q B).IsQueryBounded ((q + 1) * (T + 1) + k + 1) :=
  isQueryBounded_blsMultiSigExp false pair g₁ hB

end Experiments

end Cslib.Crypto.AIROM.SaltedBLSPoP
