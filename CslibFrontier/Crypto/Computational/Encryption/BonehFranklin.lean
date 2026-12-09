/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Basic Boneh–Franklin IBE (`BasicIdent`) and fixed-group selective ROM reduction

This module formalizes Basic Boneh–Franklin identity-based encryption (`BasicIdent`;
[BonehFranklin2003], Section 4.1; cf. [BonehShoup2023], Section 15.6.3, pp. 648–650) over a
prime-order pairing group family (`Cslib.Crypto.PairingGroupFamily`) using `Cslib.Crypto.IBE`,
proves its unconditional decryption correctness, and proves a fixed-group concrete,
distribution-level selective-ID random-oracle reduction step toward [BonehShoup2023], Section
15.6.3, Theorem 15.6 (and [BonehFranklin2003], Section 4.1, Theorem 4.1):

* **Construction and correctness (`bonehFranklinIBE`, `bonehFranklin_pairing_identity`,
  `bonehFranklinIBE_decrypt_encrypt`, `bonehFranklinIBE_correct`):** setup samples `s ← ZMod q`
  uniformly and publishes `mpk = s • g₁`; key generation for `id` outputs `s • H₁(id) ∈ G₀`;
  encryption of `m : BitVec len` under `id` samples `r ← ZMod q` uniformly and outputs
  `(r • g₁, m ^^^ H₂(r • e(H₁(id), mpk)))`; decryption computes `v ^^^ H₂(e(sk, u))` and recovers
  `some m` unconditionally ([BonehShoup2023], Section 15.6.3.1, pp. 648–649).
* **Fixed-group concrete selective-ID random-oracle reduction step (`bfSelectiveROMGame`,
  `bfSelectiveToDBDH`, `bfDBDHRealGame`, `bfDBDHRandGame`, `eval_dbdhReal_bfSelectiveToDBDH`,
  `bfSelectiveROMAdvantage_le_dbdh_add`):** modeling `H₁ : ID → G₀` and `H₂ : GT → BitVec len` as
  lazy random oracles and running a randomized (`ProbOracleComp`) two-phase selective-ID adversary
  with fresh private finite-uniform coins plus arbitrary adaptive `H₁`, non-target private-key
  extraction, and `H₂` queries ([BonehShoup2023], Section 15.6.2, Attack Game 15.7, p. 648), if the
  adversary makes at most `Q₁` queries to `H₂` in `choose` and `Q₂` queries to `H₂` in `guess`, then
  its fixed-group distinguishing advantage is at most the sum of the two fixed-group `PMF`-level
  Decision BDH distinguishing advantages ([BonehShoup2023], Section 15.6.3.2, Attack Game 15.8,
  p. 649) of `bfSelectiveToDBDH` at `bit = false` and `bit = true` plus `2 * (Q₁ + Q₂) / q`, with no
  Coron partitioning loss in the extraction-query count because `target` is fixed upfront.

Notice that `bfSelectiveToDBDH` is a fixed-group distribution-level (`PMF Bool`) reduction with
ideal `ZMod q` sampling and no `PairingGroupFamily.DBDHDistinguisher.IsPPT` efficiency witness, so
`bfSelectiveROMAdvantage_le_dbdh_add` is a concrete reduction step toward [BonehShoup2023], Section
15.6.3, Theorem 15.6 (parallel to `CslibFrontier.Crypto.Computational.Pairing.BLS`) rather than an
asymptotic security theorem under `PairingGroupFamily.DecisionBDH`; lifting to asymptotic security
with an explicit uniform strict-PPT Decision BDH reduction and finite-precision exponent sampling is
left to follow-up work.

## Main definitions

* `Cslib.Crypto.bonehFranklinIBE`: Basic Boneh–Franklin IBE scheme over `PairingGroupFamily` for
  `BitVec len` plaintexts.
* `Cslib.Crypto.BFOracleQuery`, `Cslib.Crypto.BFOracleResp`, `Cslib.Crypto.BFSelectiveAdversary`,
  `Cslib.Crypto.h2QueryBound`: random-oracle interface (`H₁`, `Extract`, `H₂`), randomized
  (`ProbOracleComp`) two-phase selective-ID adversary, and worst-case `H₂` query-count predicate
  (charging `0` for private coins, `H₁`, and `Extract`).
* `Cslib.Crypto.BFRealState`, `Cslib.Crypto.bfRealHandler`, `Cslib.Crypto.bfSelectiveROMGame`:
  lazy-cache real random-oracle handler and fixed-group selective-ID random-oracle experiment.
* `Cslib.Crypto.BFSimState`, `Cslib.Crypto.bfSimHandler`, `Cslib.Crypto.bfSelectiveToDBDH`,
  `Cslib.Crypto.bfDBDHRealGame`, `Cslib.Crypto.bfDBDHRandGame`: simulated random-oracle handler
  embedding `(u₀, v₀) = (α • g₀, β • g₀)`, the resulting `PMF`-level Decision BDH distinguisher, and
  the fixed-group real and random `PMF`-level Decision BDH experiments.

## Main results

* `Cslib.Crypto.bonehFranklin_pairing_identity`, `Cslib.Crypto.bonehFranklinIBE_decrypt_encrypt`,
  `Cslib.Crypto.bonehFranklinIBE_correct`: pairing bilinearity identity and unconditional IBE
  correctness ([BonehShoup2023], Section 15.6.3.1, pp. 648–649).
* `Cslib.Crypto.eval_dbdhReal_bfSelectiveToDBDH`: `bfDBDHRealGame` on `bfSelectiveToDBDH` reproduces
  `bfSelectiveROMGame` identically.
* `Cslib.Crypto.bfSelectiveROMAdvantage_le_dbdh_add`: fixed-group concrete selective-ID
  distinguishing-advantage bound in the random-oracle model with `2 * (Q₁ + Q₂) / q` hash-query loss
  (concrete reduction step toward [BonehShoup2023], Section 15.6.3, Theorem 15.6).

## References

* [D. Boneh, M. Franklin, *Identity-Based Encryption from the Weil Pairing*][BonehFranklin2003],
  Section 4.1 (Theorem 4.1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.6.1–15.6.3 (Definition 15.8, p. 644; Attack Game 15.7,
  p. 648; Section 15.6.3.1, pp. 648–649; Attack Game 15.8 and Theorem 15.6, pp. 649–650).
-/

public section

namespace Cslib.Crypto

open Cslib (ProbComp OracleComp ProbOracleComp)
open Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Core pairing identity and Basic Boneh–Franklin IBE construction -/

/-- Core bilinearity identity underlying Boneh–Franklin decryption
([BonehShoup2023], Section 15.6.3.1, p. 649): `e(s • Q_id, r • g₁) = r • e(Q_id, s • g₁)`. -/
theorem bonehFranklin_pairing_identity (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s r : ZMod (P.G₀.order d)) (qId : P.G₀.Carrier d) :
    P.pair d (s • qId) (r • P.G₁.generator d) =
      r • P.pair d qId (s • P.G₁.generator d) := by
  rw [P.pair_smul_smul, LinearMap.map_smul, smul_smul, mul_comm s r]

/-- Basic Boneh–Franklin IBE scheme (`BasicIdent`; cf. [BonehShoup2023], Section 15.6.3.1,
pp. 648–649) over a pairing group family `P` at group parameters `d`, sampling master secret
`s ∈ ZMod q` and encryption randomness `r ∈ ZMod q` uniformly, with hash functions
`H₁ : ID → G₀` and `H₂ : GT → BitVec len` and one-time-pad XOR masking on `BitVec len`. -/
@[expose] noncomputable def bonehFranklinIBE (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len) :
    IBE (P.G₁.Carrier d) (ZMod (P.G₀.order d)) ID (P.G₀.Carrier d)
      (BitVec len) (P.G₁.Carrier d × BitVec len) where
  setup := do
    let s ← $ᵗ ZMod (P.G₀.order d)
    return (s • P.G₁.generator d, s)
  keyGen msk id := pure (msk • H₁ id)
  encrypt mpk id m := do
    let r ← $ᵗ ZMod (P.G₀.order d)
    let gId := P.pair d (H₁ id) mpk
    return (r • P.G₁.generator d, m ^^^ H₂ (r • gId))
  decrypt sk ct := some (ct.snd ^^^ H₂ (P.pair d sk ct.fst))

/-- Decrypting an explicit Boneh–Franklin ciphertext `(r • g₁, m ^^^ H₂(r • e(H₁(id), s • g₁)))`
with private key `s • H₁(id)` recovers `some m`. -/
theorem bonehFranklinIBE_decrypt_encrypt (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len)
    (s r : ZMod (P.G₀.order d)) (id : ID) (m : BitVec len) :
    (bonehFranklinIBE P d len H₁ H₂).decrypt (s • H₁ id)
      (r • P.G₁.generator d, m ^^^ H₂ (r • P.pair d (H₁ id) (s • P.G₁.generator d))) =
      some m := by
  dsimp only [bonehFranklinIBE]
  rw [bonehFranklin_pairing_identity, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- **Correctness of Basic Boneh–Franklin IBE** ([BonehShoup2023], Section 15.6.3.1, pp. 648–649):
decrypting any supported ciphertext with the extracted private key recovers the plaintext
identically. -/
theorem bonehFranklinIBE_correct (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} (len : ℕ) (H₁ : ID → P.G₀.Carrier d) (H₂ : P.GT.Carrier d → BitVec len) :
    (bonehFranklinIBE P d len H₁ H₂).Correct := by
  intro keys hkeys id m sk hsk ct hct
  simp only [bonehFranklinIBE, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsk hct
  rcases hkeys with ⟨s, -, rfl⟩
  rcases hct with ⟨r, -, rfl⟩
  subst hsk
  exact bonehFranklinIBE_decrypt_encrypt P d len H₁ H₂ s r id m

/-! ### Fixed-group concrete selective-ID ROM reduction step toward Decision BDH -/

section SelectiveROM

/-- Oracle queries available to a selective-ID random-oracle Boneh–Franklin adversary:
`h1 id` queries `H₁(id) ∈ G₀`, `extract id` queries `K_id` (returning `none` on the challenge
identity), and `h2 w` queries `H₂(w) ∈ BitVec len`. -/
inductive BFOracleQuery (ID GT : Type) where
  /-- Hash an identity `id` into `G₀`. -/
  | h1 (id : ID)
  /-- Extract the private key for `id` (refused on the challenge identity). -/
  | extract (id : ID)
  /-- Hash a target-group element `w ∈ GT` into a `len`-bit mask. -/
  | h2 (w : GT)
  deriving DecidableEq

/-- Response type for `BFOracleQuery`. -/
@[expose] def BFOracleResp (G₀ : Type) (len : ℕ) {ID GT : Type} :
    BFOracleQuery ID GT → Type
  | .h1 _ => G₀
  | .extract _ => Option G₀
  | .h2 _ => BitVec len

/-- A randomized two-phase selective-ID adversary against Boneh–Franklin `BasicIdent` in the
random-oracle model ([BonehShoup2023], Section 15.6.2, Attack Game 15.7, p. 648): it commits to
`target : ID`, uses private finite-uniform coins together with adaptive `H₁`/`Extract`/`H₂` queries
in `choose` (`ProbOracleComp`) to output `(m₀, m₁, state)`, receives the challenge ciphertext
`(U*, V*)`, and outputs a guess bit in `guess`. -/
structure BFSelectiveAdversary (ID G₀ G₁ GT State : Type) (len : ℕ) where
  /-- The challenge identity committed to before seeing the master public key. -/
  target : ID
  /-- Phase 1: given `mpk`, sample private coins, query `H₁`/`Extract`/`H₂`, and output
  `(m₀, m₁, state)`. -/
  choose : G₁ → ProbOracleComp (BFOracleResp G₀ len (ID := ID) (GT := GT))
    (BitVec len × BitVec len × State)
  /-- Phase 2: given `state` and challenge ciphertext `(U*, V*)`, sample private coins, query
  oracles, and output a guess bit. -/
  guess : State → (G₁ × BitVec len) →
    ProbOracleComp (BFOracleResp G₀ len (ID := ID) (GT := GT)) Bool

/-- Worst-case `H₂` query budget for a randomized oracle program (`1` per `.inr (.h2 _)` query; `0`
for private coin draws `.inl _` as well as `.inr (.h1 _)` and `.inr (.extract _)`). -/
@[expose] def h2QueryBound {ID G₀ GT α : Type} {len : ℕ}
    (prog : ProbOracleComp (BFOracleResp G₀ len (ID := ID) (GT := GT)) α) (bound : ℕ) : Prop :=
  OracleComp.IsCostBounded (fun | .inr (.h2 _) => 1 | _ => 0) prog bound

/-- State of the real Boneh–Franklin ROM handler: lazy `H₁` and `H₂` caches. -/
@[ext] structure BFRealState (ID G₀ GT : Type) (len : ℕ) where
  /-- Lazy cache for `H₁ : ID → G₀`. -/
  h1Cache : Cache (fun _ : ID => G₀)
  /-- Lazy cache for `H₂ : GT → BitVec len`. -/
  h2Cache : Cache (fun _ : GT => BitVec len)

/-- Initial empty ROM state. -/
private def BFRealState.empty (ID G₀ GT : Type) (len : ℕ) : BFRealState ID G₀ GT len where
  h1Cache := fun _ => none
  h2Cache := fun _ => none

/-- Real ROM oracle handler for Boneh–Franklin `BasicIdent`: `H₁` maps identities uniformly into
`G₀`, `Extract` returns `s • H₁(id)` for `id ≠ target` and `none` for `id = target`, and `H₂`
maps `GT` uniformly into `BitVec len`. -/
@[expose] noncomputable def bfRealHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID) (s : ZMod (P.G₀.order d))
    (q : BFOracleQuery ID (P.GT.Carrier d)) :
    StateT (BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len) PMF
      (BFOracleResp (P.G₀.Carrier d) len q) :=
  fun st =>
    match q with
    | .h1 id =>
      (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
        id st.h1Cache).map fun ⟨v, c1'⟩ => (v, ⟨c1', st.h2Cache⟩)
    | .extract id =>
      if id = target then
        PMF.pure (none, st)
      else
        (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
          id st.h1Cache).map fun ⟨v, c1'⟩ => (some (s • v), ⟨c1', st.h2Cache⟩)
    | .h2 w =>
      (answer (fun _ => (PMF.uniformOfFintype (Fin (2 ^ len))).map BitVec.ofFin) w st.h2Cache).map
        fun ⟨v, c2'⟩ => (v, ⟨st.h1Cache, c2'⟩)

/-- Real selective-ID ROM IND-sID-CPA experiment for Boneh–Franklin `BasicIdent` at fixed group
parameters `d` and challenge bit `bit`. -/
@[expose] noncomputable def bfSelectiveROMGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) : Game := do
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let r ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let mpk := s • P.G₁.generator d
  let ⟨⟨m₀, m₁, state⟩, st₁⟩ ←
    ProbOracleComp.runWith (bfRealHandler P d len A.target s) (A.choose mpk)
      ⟨fun _ => none, fun _ => none⟩
  let ⟨qStar, h1Cache'⟩ ← answer
    (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
    A.target st₁.h1Cache
  let gStar := P.pair d qStar mpk
  let ⟨mask, h2Cache'⟩ ← answer
    (fun _ => (PMF.uniformOfFintype (Fin (2 ^ len))).map BitVec.ofFin) (r • gStar) st₁.h2Cache
  let ct := (r • P.G₁.generator d, (if bit then m₁ else m₀) ^^^ mask)
  let ⟨guess, _⟩ ← ProbOracleComp.runWith (bfRealHandler P d len A.target s)
    (A.guess state ct) ⟨h1Cache', h2Cache'⟩
  return guess

/-- State of the DBDH reduction's simulated ROM handler: exponent cache `tCache : ID → Option
(ZMod q)` for `id ≠ target`, lazy `H₂` cache, and a log of `GT` points queried to `H₂`. -/
@[ext] structure BFSimState (ID GT : Type) (q len : ℕ) where
  /-- Cached exponents `t` for `id ≠ target`, representing `H₁(id) = t • g₀`. -/
  tCache : Cache (fun _ : ID => ZMod q)
  /-- Lazy cache for `H₂ : GT → BitVec len`. -/
  h2Cache : Cache (fun _ : GT => BitVec len)
  /-- Log of `GT` points queried to `H₂` (used for the identical-until-bad proof). -/
  h2Log : List GT

/-- Initial empty simulation state. -/
private def BFSimState.empty (ID GT : Type) (q len : ℕ) : BFSimState ID GT q len where
  tCache := fun _ => none
  h2Cache := fun _ => none
  h2Log := []

/-- Simulated ROM oracle handler used in the Decision BDH reduction: given `(u₀ = α • g₀, v₀ =
β • g₀)`, answers `H₁(target) = v₀`, `H₁(id) = t • g₀` for `id ≠ target`, and `Extract(id) =
some (t • u₀) = some (α • (t • g₀))`. -/
@[expose] noncomputable def bfSimHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (q : BFOracleQuery ID (P.GT.Carrier d)) :
    StateT (BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) PMF
      (BFOracleResp (P.G₀.Carrier d) len q) :=
  fun st =>
    match q with
    | .h1 id =>
      if id = target then
        PMF.pure (v₀, st)
      else
        (answer (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) id st.tCache).map
          fun ⟨t, tc'⟩ => (t • P.G₀.generator d, ⟨tc', st.h2Cache, st.h2Log⟩)
    | .extract id =>
      if id = target then
        PMF.pure (none, st)
      else
        (answer (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) id st.tCache).map
          fun ⟨t, tc'⟩ => (some (t • u₀), ⟨tc', st.h2Cache, st.h2Log⟩)
    | .h2 w =>
      (answer (fun _ => (PMF.uniformOfFintype (Fin (2 ^ len))).map BitVec.ofFin) w st.h2Cache).map
        fun ⟨v, c2'⟩ => (v, ⟨st.tCache, c2', w :: st.h2Log⟩)

/-- Fixed-group distribution-level (`PMF Bool`) Decision BDH distinguisher derived from a
randomized selective-ID Boneh–Franklin ROM adversary `A` at challenge bit `bit`. -/
@[expose] noncomputable def bfSelectiveToDBDH (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (w₁ : P.G₁.Carrier d) (z : P.GT.Carrier d) : PMF Bool := do
  let ⟨⟨m₀, m₁, state⟩, st₁⟩ ←
    ProbOracleComp.runWith (bfSimHandler P d len A.target u₀ v₀) (A.choose u₁)
      ⟨fun _ => none, fun _ => none, []⟩
  let ⟨mask, h2Cache'⟩ ←
    answer (fun _ => (PMF.uniformOfFintype (Fin (2 ^ len))).map BitVec.ofFin) z st₁.h2Cache
  let ct := (w₁, (if bit then m₁ else m₀) ^^^ mask)
  let ⟨guess, _⟩ ← ProbOracleComp.runWith (bfSimHandler P d len A.target u₀ v₀)
    (A.guess state ct) ⟨st₁.tCache, h2Cache', st₁.h2Log⟩
  return guess

/-- Fixed-group real Decision BDH experiment ([BonehShoup2023], Attack Game 15.8, Experiment 0,
p. 649) running a `PMF`-level distinguisher `D` on `(α • g₀, α • g₁, β • g₀, γ • g₁,
(α * β * γ) • g_T)` for uniform `α, β, γ : ZMod q`. -/
@[expose] noncomputable def bfDBDHRealGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.G₁.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d →
      P.GT.Carrier d → Game) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let b ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let c ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  D (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₀.generator d)
    (c • P.G₁.generator d) ((a * b * c) • P.GT.generator d)

/-- Fixed-group random Decision BDH experiment ([BonehShoup2023], Attack Game 15.8, Experiment 1,
p. 649) running a `PMF`-level distinguisher `D` on `(α • g₀, α • g₁, β • g₀, γ • g₁, δ • g_T)`
for independent uniform `α, β, γ, δ : ZMod q`. -/
@[expose] noncomputable def bfDBDHRandGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.G₁.Carrier d → P.G₀.Carrier d → P.G₁.Carrier d →
      P.GT.Carrier d → Game) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let b ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let c ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let e ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  D (a • P.G₀.generator d) (a • P.G₁.generator d) (b • P.G₀.generator d)
    (c • P.G₁.generator d) (e • P.GT.generator d)

/-! #### State-simulation bridge: real ROM game = real DBDH world of `bfSelectiveToDBDH` -/

/-- Lift a stateful external-oracle handler to answer private finite-uniform draws cleanly via
`StateT.lift ∘ ProbComp.unifOracle`. -/
private noncomputable abbrev withCoins {Query State : Type} {spec : Query → Type}
    (h : (q : Query) → StateT State PMF (spec q)) :
    (q : ℕ ⊕ Query) → StateT State PMF ((Cslib.probOracleSpec spec) q) :=
  OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h

/-- State projection mapping simulation state `(tCache, h2Cache, h2Log)` (with fixed target hash
`v₀`) to real ROM state `(h1Cache, h2Cache)` where `h1Cache target = some v₀`. -/
private def projectSimState (P : PairingGroupFamily) (d : P.G₀.Desc) {ID : Type} [DecidableEq ID]
    (len : ℕ) (target : ID) (v₀ : P.G₀.Carrier d)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) :
    BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len where
  h1Cache := fun id => if id = target then some v₀ else (st.tCache id).map (· • P.G₀.generator d)
  h2Cache := st.h2Cache

private theorem bfSimHandler_map_project (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (a : ZMod (P.G₀.order d)) (v₀ : P.G₀.Carrier d)
    (q : BFOracleQuery ID (P.GT.Carrier d))
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) :
    (bfSimHandler P d len target (a • P.G₀.generator d) v₀ q st).map
        (fun out => (out.1, projectSimState P d len target v₀ out.2)) =
      bfRealHandler P d len target a q (projectSimState P d len target v₀ st) := by
  cases q with
  | h1 id =>
    by_cases hid : id = target
    · subst hid
      simp [bfSimHandler, bfRealHandler, projectSimState, answer]
    · simp only [bfSimHandler, bfRealHandler, projectSimState, hid, ↓reduceIte, answer]
      cases htc : st.tCache id with
      | some t => simp
      | none =>
        simp only [Option.map_none, PMF.map_comp, Function.comp_def]
        congr 1
        funext t
        refine Prod.ext rfl (BFRealState.ext (funext fun id' => ?_) rfl)
        by_cases h1 : id' = target
        · simp [h1, Ne.symm hid]
        · by_cases h2 : id' = id
          · subst h2
            simp [hid]
          · simp [h1, h2, Function.update_of_ne]
  | extract id =>
    by_cases hid : id = target
    · subst hid
      simp [bfSimHandler, bfRealHandler, projectSimState]
    · simp only [bfSimHandler, bfRealHandler, projectSimState, hid, ↓reduceIte, answer]
      cases htc : st.tCache id with
      | some t => simp [smul_smul, mul_comm t a]
      | none =>
        simp only [Option.map_none, PMF.map_comp, Function.comp_def]
        congr 1
        funext t
        refine Prod.ext (by rw [smul_smul, smul_smul, mul_comm t a])
          (BFRealState.ext (funext fun id' => ?_) rfl)
        by_cases h1 : id' = target
        · simp [h1, Ne.symm hid]
        · by_cases h2 : id' = id
          · subst h2
            simp [hid]
          · simp [h1, h2, Function.update_of_ne]
  | h2 w =>
    simp only [bfSimHandler, bfRealHandler, projectSimState, answer]
    cases hc2 : st.h2Cache w with
    | some v => simp
    | none => simp [PMF.map_comp, Function.comp_def]

/-- Once `h1Cache target = some v`, every transition of `bfRealHandler` preserves it. -/
private theorem bfRealHandler_preserves_h1 (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID) (s : ZMod (P.G₀.order d))
    (prog : ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len) (v : P.G₀.Carrier d)
    (hv : st.h1Cache target = some v) :
    ∀ out ∈ ((OracleComp.interpret (withCoins (bfRealHandler P d len target s)) prog).run
      st).support,
      out.2.h1Cache target = some v := by
  rintro ⟨res, s'⟩ hout
  refine OracleComp.run_interpret_invariant (withCoins (bfRealHandler P d len target s))
    (fun state => state.h1Cache target = some v) ?_ prog st hv res s' hout
  intro q' st' hst' ans next hnext
  rcases q' with _ | q'
  · simp only [withCoins, OracleComp.sumHandler, StateT.lift, bind_pure_comp,
      PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨_, -, heq⟩; cases heq; exact hst'
  cases q' with
  | h1 id' =>
    simp only [bfRealHandler, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨⟨_, c1'⟩, hc1', heq⟩
    cases heq
    by_cases h' : id' = target
    · subst h'
      simp only [answer, hst', PMF.mem_support_pure_iff] at hc1'
      cases hc1'; exact hst'
    · simp only [answer] at hc1'
      cases hlook : st'.h1Cache id' with
      | some _ =>
        simp only [hlook, PMF.mem_support_pure_iff] at hc1'
        cases hc1'; exact hst'
      | none =>
        simp only [hlook, PMF.mem_support_map_iff] at hc1'
        rcases hc1' with ⟨_, -, heq2⟩
        cases heq2
        simp [Function.update_of_ne (Ne.symm h'), hst']
  | extract id' =>
    by_cases h' : id' = target
    · subst h'
      simp only [bfRealHandler, ↓reduceIte, PMF.mem_support_pure_iff] at hnext
      cases hnext; exact hst'
    · simp only [bfRealHandler, h', ↓reduceIte, PMF.mem_support_map_iff] at hnext
      rcases hnext with ⟨⟨_, c1'⟩, hc1', heq⟩
      cases heq
      simp only [answer] at hc1'
      cases hlook : st'.h1Cache id' with
      | some _ =>
        simp only [hlook, PMF.mem_support_pure_iff] at hc1'
        cases hc1'; exact hst'
      | none =>
        simp only [hlook, PMF.mem_support_map_iff] at hc1'
        rcases hc1' with ⟨_, -, heq2⟩
        cases heq2
        simp [Function.update_of_ne (Ne.symm h'), hst']
  | h2 w =>
    simp only [bfRealHandler, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨⟨_, _⟩, _, heq⟩
    cases heq
    exact hst'

/-- Single-key presampling step on a non-target identity `id ≠ target`. -/
private theorem bfRealHandler_presample_ne_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α β : Type} [DecidableEq ID] (len : ℕ) (target id : ID) (hid : id ≠ target)
    (s : ZMod (P.G₀.order d)) (f : P.G₀.Carrier d → β)
    (cont : β → ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID)
      (GT := P.GT.Carrier d)) α)
    (st : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len) (ht : st.h1Cache target = none)
    (ih : ∀ r st', st'.h1Cache target = none →
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
        (OracleComp.interpret (withCoins (bfRealHandler P d len target s)) (cont r)).run
          ⟨Function.update st'.h1Cache target (some (b • P.G₀.generator d)), st'.h2Cache⟩) =
        ((OracleComp.interpret (withCoins (bfRealHandler P d len target s)) (cont r)).run
          st').bind fun out =>
          (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
            target out.2.h1Cache).map fun ⟨_, c1'⟩ => (out.1, ⟨c1', out.2.h2Cache⟩)) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
      ((answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
        id (Function.update st.h1Cache target (some (b • P.G₀.generator d)))).map
        fun ⟨v, c1'⟩ => (f v, (⟨c1', st.h2Cache⟩ : BFRealState ID _ _ len))).bind fun x =>
          (OracleComp.interpret (withCoins (bfRealHandler P d len target s)) (cont x.1)).run x.2) =
      (((answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
        id st.h1Cache).map fun ⟨v, c1'⟩ =>
          (f v, (⟨c1', st.h2Cache⟩ : BFRealState ID _ _ len))).bind fun x =>
          (OracleComp.interpret (withCoins (bfRealHandler P d len target s)) (cont x.1)).run
            x.2).bind
        fun out =>
          (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
            target out.2.h1Cache).map fun ⟨_, c1'⟩ => (out.1, ⟨c1', out.2.h2Cache⟩) := by
  cases hlook : st.h1Cache id with
  | some v =>
    simp only [answer, Function.update_of_ne hid, hlook, PMF.pure_map, PMF.pure_bind]
    exact ih (f v) st ht
  | none =>
    simp only [answer, Function.update_of_ne hid, hlook, PMF.map_comp, Function.comp_def,
      PMF.bind_map, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun t => ?_)
    have hcomm : ∀ b : ZMod (P.G₀.order d),
        Function.update (Function.update st.h1Cache target (some (b • P.G₀.generator d)))
          id (some (t • P.G₀.generator d)) =
        Function.update (Function.update st.h1Cache id (some (t • P.G₀.generator d)))
          target (some (b • P.G₀.generator d)) := fun _ => Function.update_comm (Ne.symm hid) ..
    simp_rw [hcomm]
    have ht' : (⟨Function.update st.h1Cache id (some (t • P.G₀.generator d)),
        st.h2Cache⟩ : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len).h1Cache target =
        none := by dsimp only; rw [Function.update_of_ne (Ne.symm hid), ht]
    simpa only [answer, PMF.map_comp, Function.comp_def] using
      ih (f (t • P.G₀.generator d))
        ⟨Function.update st.h1Cache id (some (t • P.G₀.generator d)), st.h2Cache⟩ ht'

/-- Single-key presampling law for `bfRealHandler` on `H₁(target)`. -/
private theorem bfRealHandler_presample_target (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID) (s : ZMod (P.G₀.order d))
    (prog : ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len)
    (ht : st.h1Cache target = none) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
      (OracleComp.interpret (withCoins (bfRealHandler P d len target s)) prog).run
        ⟨Function.update st.h1Cache target (some (b • P.G₀.generator d)), st.h2Cache⟩) =
      ((OracleComp.interpret (withCoins (bfRealHandler P d len target s)) prog).run
        st).bind fun out =>
        (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
          target out.2.h1Cache).map fun ⟨_, c1'⟩ => (out.1, ⟨c1', out.2.h2Cache⟩) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind, answer, ht,
      PMF.map_comp, Function.comp_def]; rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, PMF.monad_bind_eq_bind]
    rcases q with _ | q
    · simp only [withCoins, OracleComp.sumHandler, StateT.lift, bind_pure_comp,
        PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, PMF.bind_bind]
      rw [PMF.bind_comm]; exact congrArg _ (funext fun r => ih r st ht)
    cases q with
    | h1 id =>
      by_cases hid : id = target
      · subst hid
        simp only [bfRealHandler, answer_of_some _ _ _ _ (Function.update_self ..),
          answer_of_none _ _ _ ht, PMF.pure_map, PMF.pure_bind, PMF.map_comp, PMF.bind_map,
          PMF.bind_bind, Function.comp_def]
        refine congrArg _ (funext fun b => ?_)
        have hpres := bfRealHandler_preserves_h1 P d len id s (cont (b • P.G₀.generator d))
          ⟨Function.update st.h1Cache id (some (b • P.G₀.generator d)), st.h2Cache⟩
          (b • P.G₀.generator d) (Function.update_self ..)
        exact ((PMF.bind_congr_on_support _ _ PMF.pure fun out hout => by
          simp [answer, hpres out hout]).trans (PMF.bind_pure _)).symm
      · simp only [bfRealHandler]
        exact bfRealHandler_presample_ne_step P d len target id hid s _root_.id cont st ht ih
    | extract id =>
      by_cases hid : id = target
      · subst hid; simpa only [bfRealHandler, ↓reduceIte, PMF.pure_bind] using ih none st ht
      · simp only [bfRealHandler, hid, ↓reduceIte]
        exact bfRealHandler_presample_ne_step P d len target id hid s (fun v => some (s • v))
          cont st ht ih
    | h2 w =>
      simp only [bfRealHandler]
      cases hlook : st.h2Cache w with
      | some v =>
        simpa only [answer_of_some _ _ _ _ hlook, PMF.pure_map, PMF.pure_bind] using ih v st ht
      | none =>
        simp only [answer_of_none _ _ _ hlook, PMF.map_comp, Function.comp_def, PMF.bind_map,
          PMF.bind_bind]
        rw [PMF.bind_comm]
        exact congrArg _ (funext fun i =>
          ih (BitVec.ofFin i) ⟨st.h1Cache, Function.update st.h2Cache w (some (BitVec.ofFin i))⟩ ht)

/-- Shorthand for the uniform distribution over `BitVec len` (pushforward of uniform `Fin (2^len)`
along `BitVec.ofFin`). -/
private noncomputable abbrev unifBitVec (len : ℕ) : PMF (BitVec len) :=
  (PMF.uniformOfFintype (Fin (2 ^ len))).map BitVec.ofFin

/-- For fixed scalars `(a, b, c)`, running `bfSelectiveToDBDH` at the real DBDH tuple equals
running the real handler from the state with `H₁(target)` pre-set to `b • g₀`. -/
private theorem bfSelectiveToDBDH_real_eq_preset (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (a b c : ZMod (P.G₀.order d)) :
    bfSelectiveToDBDH P d len A bit (a • P.G₀.generator d) (a • P.G₁.generator d)
        (b • P.G₀.generator d) (c • P.G₁.generator d) ((a * b * c) • P.GT.generator d) =
      ((OracleComp.interpret (withCoins (bfRealHandler P d len A.target a))
          (A.choose (a • P.G₁.generator d))).run
          ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)),
            fun _ => none⟩).bind
        fun out₁ =>
          (answer (fun _ => unifBitVec len)
              ((a * b * c) • P.GT.generator d) out₁.2.h2Cache).bind fun mask =>
            ((OracleComp.interpret (withCoins (bfRealHandler P d len A.target a))
                (A.guess out₁.1.2.2 (c • P.G₁.generator d,
                  (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))).run
                ⟨out₁.2.h1Cache, mask.2⟩).bind fun out₂ => PMF.pure out₂.1 := by
  simp only [bfSelectiveToDBDH, ProbOracleComp.runWith_eq_run_interpret,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  have hproj (q : ℕ ⊕ BFOracleQuery ID (P.GT.Carrier d))
      (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) :
      (withCoins (bfSimHandler P d len A.target (a • P.G₀.generator d)
          (b • P.G₀.generator d)) q st).map
          (fun out => (out.1, projectSimState P d len A.target (b • P.G₀.generator d) out.2)) =
        withCoins (bfRealHandler P d len A.target a) q
          (projectSimState P d len A.target (b • P.G₀.generator d) st) := by
    rcases q with _ | q
    · simp [withCoins, OracleComp.sumHandler, StateT.lift, PMF.map_bind]
    · exact bfSimHandler_map_project P d len A.target a (b • P.G₀.generator d) q st
  have h1 := OracleComp.run_interpret_map_state
    (withCoins (bfSimHandler P d len A.target (a • P.G₀.generator d) (b • P.G₀.generator d)))
    (withCoins (bfRealHandler P d len A.target a))
    (projectSimState P d len A.target (b • P.G₀.generator d)) hproj
    (A.choose (a • P.G₁.generator d)) (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)
  have hinit : projectSimState P d len A.target (b • P.G₀.generator d)
      (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len) =
      ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)), fun _ => none⟩ :=
    BFRealState.ext (funext fun id' => by
      by_cases h : id' = A.target <;> simp [projectSimState, BFSimState.empty, h]) rfl
  rw [hinit] at h1
  rw [← h1, PMF.bind_map]
  refine congrArg _ (funext fun out₁ => congrArg _ (funext fun mask => ?_))
  have h2 := OracleComp.run_interpret_map_state
    (withCoins (bfSimHandler P d len A.target (a • P.G₀.generator d) (b • P.G₀.generator d)))
    (withCoins (bfRealHandler P d len A.target a))
    (projectSimState P d len A.target (b • P.G₀.generator d)) hproj
    (A.guess out₁.1.2.2 (c • P.G₁.generator d,
      (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))
    ⟨out₁.2.tCache, mask.2, out₁.2.h2Log⟩
  change _ = ((OracleComp.interpret (withCoins (bfRealHandler P d len A.target a)) _).run
    (projectSimState P d len A.target (b • P.G₀.generator d)
      ⟨out₁.2.tCache, mask.2, out₁.2.h2Log⟩)).bind _
  rw [← h2, PMF.bind_map]; rfl

/-- The real Decision BDH world of `bfSelectiveToDBDH` equals `bfSelectiveROMGame` identically. -/
theorem eval_dbdhReal_bfSelectiveToDBDH (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) :
    bfDBDHRealGame P d (bfSelectiveToDBDH P d len A bit) =
      bfSelectiveROMGame P d len A bit := by
  simp only [bfDBDHRealGame, bfSelectiveROMGame, ProbOracleComp.runWith_eq_run_interpret,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun c => ?_)
  simp_rw [bfSelectiveToDBDH_real_eq_preset]
  have hpre := bfRealHandler_presample_target P d len A.target a
    (A.choose (a • P.G₁.generator d)) (BFRealState.empty ID (P.G₀.Carrier d) (P.GT.Carrier d) len)
    rfl
  let post (out₁ : (BitVec len × BitVec len × State) ×
      BFRealState ID (P.G₀.Carrier d) (P.GT.Carrier d) len) : Game :=
    (answer (fun _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (· • P.G₀.generator d))
        A.target out₁.2.h1Cache).bind fun qStar =>
      (answer (fun _ => unifBitVec len)
          (c • P.pair d qStar.1 (a • P.G₁.generator d)) out₁.2.h2Cache).bind fun mask =>
        ((OracleComp.interpret (withCoins (bfRealHandler P d len A.target a))
            (A.guess out₁.1.2.2 (c • P.G₁.generator d,
              (if bit then out₁.1.2.1 else out₁.1.1) ^^^ mask.1))).run
            ⟨qStar.2, mask.2⟩).bind fun out₂ => PMF.pure out₂.1
  trans ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
      (OracleComp.interpret (withCoins (bfRealHandler P d len A.target a))
        (A.choose (a • P.G₁.generator d))).run
        ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)),
          fun _ => none⟩).bind post
  · rw [PMF.bind_bind]
    refine congrArg _ (funext fun b => PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_)
    have hmem := bfRealHandler_preserves_h1 P d len A.target a (A.choose (a • P.G₁.generator d))
      ⟨Function.update (fun _ => none) A.target (some (b • P.G₀.generator d)), fun _ => none⟩
      (b • P.G₀.generator d) (by simp) out₁ hout₁
    simp only [post, answer_of_some _ _ _ _ hmem, PMF.pure_bind,
      P.pair_smul_generator_smul_generator, smul_smul, show c * (b * a) = a * b * c by ring]
  dsimp only [BFRealState.empty] at hpre
  rw [hpre, PMF.bind_bind]
  refine congrArg _ (funext fun out₁ => ?_)
  rw [PMF.bind_map]
  cases hlook : out₁.2.h1Cache A.target with
  | some qv => simp [post, Function.comp_def, answer_of_some _ _ _ _ hlook]
  | none =>
    simp only [post, Function.comp_def, answer_of_none _ _ _ hlook, PMF.bind_map]
    exact congrArg _ (funext fun _ => by
      simp only [answer_of_some _ _ _ _ (Function.update_self ..), PMF.pure_bind])

/-! #### Random DBDH world: Identical-Until-Bad + One-Time Pad Invariance -/

/-- Idealized random-DBDH game that masks the challenge plaintext with an independent uniform
`u : BitVec len`, completely ignoring `z = δ • gT` during `H₂` queries. -/
private noncomputable def bfIdealRandomGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (w₁ : P.G₁.Carrier d) : PMF (Bool × List (P.GT.Carrier d)) := do
  let out₁ ← (OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀))
    (A.choose u₁)).run
    (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)
  let u ← unifBitVec len
  let ct := (w₁, (if bit then out₁.1.2.1 else out₁.1.1) ^^^ u)
  let out₂ ← (OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀))
    (A.guess out₁.1.2.2 ct)).run out₁.2
  return (out₂.1, out₂.2.h2Log)

/-- In `bfIdealRandomGame`, the `bit = false` and `bit = true` distributions are identical
because XOR with an independent uniform `u : BitVec len` is a bijection. -/
private theorem bfIdealRandomGame_false_eq_true (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d) :
    bfIdealRandomGame P d len A false u₀ u₁ v₀ w₁ =
      bfIdealRandomGame P d len A true u₀ u₁ v₀ w₁ := by
  simp only [bfIdealRandomGame, Bool.false_eq_true, ↓reduceIte, PMF.monad_bind_eq_bind]
  refine congrArg _ (funext fun out₁ => ?_)
  have hinv (m : BitVec len) (i : Fin (2 ^ len)) :
      (m ^^^ BitVec.ofFin (m ^^^ BitVec.ofFin i).toFin).toFin = i := by
    rw [BitVec.ofFin_toFin, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor,
      BitVec.toFin_ofFin]
  have hmask (m : BitVec len) :
      ((unifBitVec len).bind fun u =>
        ((OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀))
          (A.guess out₁.1.2.2 (w₁, m ^^^ u))).run out₁.2).bind fun out₂ =>
            PMF.pure (out₂.1, out₂.2.h2Log)) =
      ((unifBitVec len).bind fun v =>
        ((OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀))
          (A.guess out₁.1.2.2 (w₁, v))).run out₁.2).bind fun out₂ =>
            PMF.pure (out₂.1, out₂.2.h2Log)) := by
    let xorFin : Fin (2 ^ len) ≃ Fin (2 ^ len) :=
      ⟨fun i => (m ^^^ BitVec.ofFin i).toFin, fun i => (m ^^^ BitVec.ofFin i).toFin,
        hinv m, hinv m⟩
    simpa only [PMF.bind_map, Function.comp_def, xorFin, Equiv.coe_fn_mk,
      BitVec.ofFin_toFin] using
      PMF.uniformOfFintype_bind_equiv xorFin (fun j =>
        ((OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀))
          (A.guess out₁.1.2.2 (w₁, BitVec.ofFin j))).run out₁.2).bind fun out₂ =>
            PMF.pure (out₂.1, out₂.2.h2Log))
  exact (hmask out₁.1.1).trans (hmask out₁.1.2.1).symm

/-- Length of `h2Log` grows by at most the `isH2Query` query cost of an oracle program. -/
private theorem bfSimHandler_h2Log_length_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d)
    (prog : ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (bound : ℕ) (hbound : h2QueryBound prog bound)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)
    (out : α × BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)
    (hout :
      out ∈ ((OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀)) prog).run
        st).support) :
    out.2.h2Log.length ≤ st.h2Log.length + bound := by
  induction hbound generalizing st with
  | pure a n =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hout
    cases hout
    dsimp only
    omega
  | liftBind q cont n _ ih =>
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨step, hstep, hcont⟩
    have hstepLen : step.2.h2Log.length ≤
        st.h2Log.length + (match q with | .inr (.h2 _) => 1 | _ => 0) := by
      rcases q with _ | q
      · simp only [withCoins, OracleComp.sumHandler, StateT.lift, bind_pure_comp,
          PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨_, -, rfl⟩; simp
      cases q with
      | h1 id | extract id =>
        by_cases hid : id = target
        · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
          cases hstep; simp
        · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hstep
          rcases hstep with ⟨⟨_, _⟩, _, rfl⟩; simp
      | h2 _ =>
        simp only [bfSimHandler, PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨⟨_, _⟩, _, rfl⟩; simp
    have hrest := ih step.1 step.2 hcont
    rcases q with _ | (_ | _ | _) <;> simp only at hstepLen ⊢ <;> omega

/-- Preprogrammed `H₂` handler: identical to `bfSimHandler` except `H₂(z)` always returns `u`. -/
private noncomputable def bfSimHandlerProg (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d) (u : BitVec len)
    (q : BFOracleQuery ID (P.GT.Carrier d)) :
    StateT (BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) PMF
      (BFOracleResp (P.G₀.Carrier d) len q) :=
  fun st =>
    match q with
    | .h2 w =>
      if w = z then
        PMF.pure (u, ⟨st.tCache, Function.update st.h2Cache z (some u), w :: st.h2Log⟩)
      else
        bfSimHandler P d len target u₀ v₀ (.h2 w) st
    | q => bfSimHandler P d len target u₀ v₀ q st

private theorem bfSimHandler_mem_h2Log_mono (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID) (u₀ v₀ : P.G₀.Carrier d)
    (q : BFOracleQuery ID (P.GT.Carrier d))
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) {z : P.GT.Carrier d}
    (hst : z ∈ st.h2Log) {x} (hx : x ∈ (bfSimHandler P d len target u₀ v₀ q st).support) :
    z ∈ x.2.h2Log := by
  cases q with
  | h1 id | extract id =>
    by_cases hid : id = target
    · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_pure_iff] at hx; exact hx ▸ hst
    · simp only [bfSimHandler, hid, ↓reduceIte, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨⟨_, _⟩, _, rfl⟩; exact hst
  | h2 _ =>
    simp only [bfSimHandler, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨⟨_, _⟩, _, rfl⟩; exact List.mem_cons_of_mem _ hst

private theorem bfSimHandler_untilBad (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d) (u : BitVec len) :
    OracleComp.IdenticalUntilBad
      (withCoins (bfSimHandlerProg P d len target u₀ v₀ z u))
      (withCoins (bfSimHandler P d len target u₀ v₀))
      (fun st => z ∈ st.h2Log) where
  agree q st _ a st' hgood' := by
    rcases q with _ | q
    · rfl
    cases q with
    | h1 _ | extract _ => rfl
    | h2 w =>
      by_cases hw : w = z
      · subst hw
        have hzero (h : (q : BFOracleQuery ID (P.GT.Carrier d)) →
            StateT (BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) PMF
              (BFOracleResp (P.G₀.Carrier d) len q))
            (hmem : ∀ x ∈ (h (.h2 w) st).support, w ∈ x.2.h2Log) :
            h (.h2 w) st (a, st') = 0 := by
          by_contra hnz; exact hgood' (hmem (a, st') ((PMF.mem_support_iff _ _).mpr hnz))
        dsimp only [withCoins, OracleComp.sumHandler]
        rw [hzero (bfSimHandlerProg P d len target u₀ v₀ w u) fun x hx => by
            simp only [bfSimHandlerProg, ↓reduceIte, PMF.mem_support_pure_iff] at hx
            cases hx; exact List.mem_cons_self,
          hzero (bfSimHandler P d len target u₀ v₀) fun x hx => by
            simp only [bfSimHandler, PMF.mem_support_map_iff] at hx
            rcases hx with ⟨⟨_, _⟩, _, rfl⟩; exact List.mem_cons_self]
      · simp [bfSimHandlerProg, hw]
  absorb_first q st hst x hx := by
    rcases q with _ | q
    · simp only [withCoins, OracleComp.sumHandler, StateT.lift, bind_pure_comp,
        PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨_, -, rfl⟩; exact hst
    cases q with
    | h1 id | extract id =>
      exact bfSimHandler_mem_h2Log_mono P d len target u₀ v₀ _ st hst hx
    | h2 w =>
      by_cases hw : w = z
      · simp only [bfSimHandlerProg, hw, ↓reduceIte, PMF.mem_support_pure_iff] at hx
        cases hx; exact List.mem_cons_of_mem _ hst
      · simp only [bfSimHandlerProg, hw, ↓reduceIte] at hx
        exact bfSimHandler_mem_h2Log_mono P d len target u₀ v₀ (.h2 w) st hst hx
  absorb_second q st hst _ hx := by
    rcases q with _ | q
    · simp only [withCoins, OracleComp.sumHandler, StateT.lift, bind_pure_comp,
        PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨_, -, rfl⟩; exact hst
    exact bfSimHandler_mem_h2Log_mono P d len target u₀ v₀ q st hst hx

/-- State-map equivalence: running `bfSimHandlerProg` and updating `h2Cache z := some u` at the end
is identical to running `bfSimHandler` from an already-updated state `h2Cache z := some u`. -/
private theorem bfSimHandlerProg_map_update (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d) (u : BitVec len)
    (prog : ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) :
    ((OracleComp.interpret (withCoins (bfSimHandlerProg P d len target u₀ v₀ z u)) prog).run st).map
        (fun out => (out.1, (⟨out.2.tCache, Function.update out.2.h2Cache z (some u),
          out.2.h2Log⟩ : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) =
      (OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀)) prog).run
        ⟨st.tCache, Function.update st.h2Cache z (some u), st.h2Log⟩ :=
  OracleComp.run_interpret_map_state
    (withCoins (bfSimHandlerProg P d len target u₀ v₀ z u))
    (withCoins (bfSimHandler P d len target u₀ v₀))
    (fun s => ⟨s.tCache, Function.update s.h2Cache z (some u), s.h2Log⟩)
    (fun q' st' => by
      rcases q' with _ | q'
      · simp [withCoins, OracleComp.sumHandler, StateT.lift, PMF.map_bind]
      cases q' with
      | h1 id' =>
        by_cases hid' : id' = target
        · simp [bfSimHandlerProg, bfSimHandler, hid']
        · simp only [bfSimHandlerProg, bfSimHandler, hid', ↓reduceIte, answer]
          cases htc' : st'.tCache id' with
          | some _ => simp
          | none => simp [PMF.map_comp, Function.comp_def]
      | extract id' =>
        by_cases hid' : id' = target
        · simp [bfSimHandlerProg, bfSimHandler, hid']
        · simp only [bfSimHandlerProg, bfSimHandler, hid', ↓reduceIte, answer]
          cases htc' : st'.tCache id' with
          | some _ => simp
          | none => simp [PMF.map_comp, Function.comp_def]
      | h2 w' =>
        by_cases hw' : w' = z
        · subst hw'
          simp [bfSimHandlerProg, bfSimHandler, answer, Function.update_self]
        · simp only [bfSimHandlerProg, bfSimHandler, hw', ↓reduceIte, answer,
            Function.update_of_ne hw']
          cases hc' : st'.h2Cache w' with
          | some _ => simp
          | none =>
            simp only [PMF.map_comp, Function.comp_def]
            congr 1
            funext v'
            refine Prod.ext rfl (BFSimState.ext rfl ?_ rfl)
            exact Function.update_comm hw' _ _ _)
    prog st

/-- Once `h2Cache z = some u`, every transition of `bfSimHandler` preserves it. -/
private theorem bfSimHandler_preserves_h2 (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID) (u₀ v₀ : P.G₀.Carrier d)
    (z : P.GT.Carrier d) (u : BitVec len)
    (prog : ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) (hz : st.h2Cache z = some u) :
    ∀ out ∈ ((OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀)) prog).run
      st).support,
      out.2.h2Cache z = some u := by
  rintro ⟨res, s'⟩ hout
  refine OracleComp.run_interpret_invariant (withCoins (bfSimHandler P d len target u₀ v₀))
    (fun s => s.h2Cache z = some u) (fun q' st' hst' _ _ hnext => ?_) prog st hz res s' hout
  rcases q' with _ | q'
  · simp only [withCoins, OracleComp.sumHandler, StateT.lift, bind_pure_comp,
      PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨_, -, heq⟩; cases heq; exact hst'
  cases q' with
  | h1 id' | extract id' =>
    by_cases hid' : id' = target
    · simp only [bfSimHandler, hid', ↓reduceIte, PMF.mem_support_pure_iff] at hnext
      cases hnext; exact hst'
    · simp only [bfSimHandler, hid', ↓reduceIte, PMF.mem_support_map_iff] at hnext
      rcases hnext with ⟨⟨_, _⟩, _, heq⟩; cases heq; exact hst'
  | h2 w' =>
    simp only [bfSimHandler, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨⟨_, c2'⟩, hc2', heq⟩; cases heq
    by_cases hw' : w' = z
    · subst hw'; simp only [answer, hst', PMF.mem_support_pure_iff] at hc2'; cases hc2'; exact hst'
    · cases hlook' : st'.h2Cache w' with
      | some _ =>
        simp only [answer, hlook', PMF.mem_support_pure_iff] at hc2'; cases hc2'; exact hst'
      | none =>
        simp only [answer, hlook', PMF.mem_support_map_iff] at hc2'
        rcases hc2' with ⟨_, -, heq2⟩; cases heq2
        simp [Function.update_of_ne (Ne.symm hw'), hst']

private theorem bfSimHandler_presample_h2_id (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α β : Type} [DecidableEq ID] (len : ℕ) (target id : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d) (val : β) (f : ZMod (P.G₀.order d) → β)
    (cont : β → ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID)
      (GT := P.GT.Carrier d)) α)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len) (hz : st.h2Cache z = none)
    (ih : ∀ r (st' : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len), st'.h2Cache z = none →
      ((unifBitVec len).bind fun u =>
        ((OracleComp.interpret (withCoins (bfSimHandlerProg P d len target u₀ v₀ z u)) (cont r)).run
          st').map
          fun out => (out.1, u, (⟨out.2.tCache, Function.update out.2.h2Cache z (some u),
            out.2.h2Log⟩ : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) =
      ((OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀)) (cont r)).run
        st').bind fun out =>
        (answer (fun _ => unifBitVec len) z out.2.h2Cache).map
          fun ⟨u, c2'⟩ => (out.1, u, (⟨out.2.tCache, c2', out.2.h2Log⟩ :
            BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) :
    ((unifBitVec len).bind fun u =>
      (if id = target then PMF.pure (val, st)
        else (answer (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) id st.tCache).map
          fun ⟨t, tc'⟩ => (f t, (⟨tc', st.h2Cache, st.h2Log⟩ : BFSimState ..))).bind fun x =>
        ((OracleComp.interpret (withCoins (bfSimHandlerProg P d len target u₀ v₀ z u))
          (cont x.1)).run
          x.2).map fun out => (out.1, u, (⟨out.2.tCache, Function.update out.2.h2Cache z (some u),
            out.2.h2Log⟩ : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) =
    ((if id = target then PMF.pure (val, st)
      else (answer (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) id st.tCache).map
        fun ⟨t, tc'⟩ => (f t, (⟨tc', st.h2Cache, st.h2Log⟩ : BFSimState ..))).bind fun x =>
      (OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀)) (cont x.1)).run
        x.2).bind fun out =>
        (answer (fun _ => unifBitVec len) z out.2.h2Cache).map
          fun ⟨u, c2'⟩ => (out.1, u, (⟨out.2.tCache, c2', out.2.h2Log⟩ :
            BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)) := by
  by_cases hid : id = target
  · simpa only [hid, ↓reduceIte, PMF.pure_bind] using ih val st hz
  · simp only [hid, ↓reduceIte]
    cases htc : st.tCache id with
    | some t =>
      simpa only [answer_of_some _ _ _ _ htc, PMF.pure_map, PMF.pure_bind] using ih (f t) st hz
    | none =>
      simp only [answer_of_none _ _ _ htc, PMF.map_comp, Function.comp_def, PMF.bind_map,
        PMF.bind_bind]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun t => by
        simpa only [PMF.bind_map, Function.comp_def] using
          ih (f t) ⟨Function.update st.tCache id (some t), st.h2Cache, st.h2Log⟩ hz)

/-- Replacing lazy `H₂(z)` by pre-sampled `u ← BitVec len` in `bfSelectiveToDBDH` leaves the
game law unchanged. -/
private theorem bfSimHandler_presample_h2 (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID α : Type} [DecidableEq ID] (len : ℕ) (target : ID)
    (u₀ v₀ : P.G₀.Carrier d) (z : P.GT.Carrier d)
    (prog : ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) α)
    (st : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)
    (hz : st.h2Cache z = none) :
    ((unifBitVec len).bind fun u =>
      ((OracleComp.interpret (withCoins (bfSimHandlerProg P d len target u₀ v₀ z u)) prog).run
        st).map
        fun out => (out.1, u, (⟨out.2.tCache, Function.update out.2.h2Cache z (some u),
          out.2.h2Log⟩ : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len))) =
    ((OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀)) prog).run
      st).bind fun out =>
      (answer (fun _ => unifBitVec len) z out.2.h2Cache).map
        fun ⟨u, c2'⟩ => (out.1, u, (⟨out.2.tCache, c2', out.2.h2Log⟩ :
          BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len)) := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.pure_map, answer_of_none _ _ _ hz, PMF.bind_map, PMF.map_comp, Function.comp_def]; rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, PMF.monad_bind_eq_bind, PMF.map_bind]
    rcases q with _ | q
    · simp only [withCoins, OracleComp.sumHandler, StateT.lift, bind_pure_comp,
        PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, PMF.bind_bind]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun r => by
        simpa only [PMF.bind_map, Function.comp_def] using ih r st hz)
    cases q with
    | h1 id =>
      exact bfSimHandler_presample_h2_id P d len target id u₀ v₀ z v₀ (· • P.G₀.generator d)
        cont st hz ih
    | extract id =>
      exact bfSimHandler_presample_h2_id P d len target id u₀ v₀ z none (fun t => some (t • u₀))
        cont st hz ih
    | h2 w =>
      by_cases hw : w = z
      · subst hw
        simp only [bfSimHandlerProg, bfSimHandler, ↓reduceIte, answer_of_none _ _ _ hz,
          PMF.pure_bind, PMF.map_comp, Function.comp_def, PMF.bind_map, PMF.bind_bind]
        refine congrArg _ (funext fun i => ?_)
        let u := BitVec.ofFin i
        let st' : BFSimState ID (P.GT.Carrier d) (P.G₀.order d) len :=
          ⟨st.tCache, Function.update st.h2Cache w (some u), w :: st.h2Log⟩
        have hmap := bfSimHandlerProg_map_update P d len target u₀ v₀ w u (cont u) st'
        simp only [st', Function.update_idem] at hmap
        have hpres := bfSimHandler_preserves_h2 P d len target u₀ v₀ w u (cont u) st'
          (Function.update_self ..)
        have hrhs := PMF.bind_congr_on_support
          ((OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀)) (cont u)).run st')
          (fun out => (answer (fun _ => (PMF.uniformOfFintype (Fin (2 ^ len))).map BitVec.ofFin)
              w out.2.h2Cache).map
            fun ⟨u', c2'⟩ => (out.1, u', (⟨out.2.tCache, c2', out.2.h2Log⟩ : BFSimState ..)))
          (fun out => PMF.pure (out.1, u, out.2))
          fun out hout => by simp [answer_of_some _ _ _ _ (hpres out hout)]
        rw [hrhs]
        change _ = (((OracleComp.interpret (withCoins (bfSimHandler P d len target u₀ v₀))
          (cont u)).run st').map fun out => (out.1, u, out.2))
        rw [← hmap, PMF.map_comp]; rfl
      · simp only [bfSimHandlerProg, bfSimHandler, hw, ↓reduceIte]
        cases hlook : st.h2Cache w with
        | some v =>
          simpa only [answer_of_some _ _ _ _ hlook, PMF.pure_map, PMF.pure_bind] using
            ih v ⟨st.tCache, st.h2Cache, w :: st.h2Log⟩ hz
        | none =>
          simp only [answer_of_none _ _ _ hlook, PMF.map_comp, Function.comp_def, PMF.bind_map,
            PMF.bind_bind]
          rw [PMF.bind_comm]
          exact congrArg _ (funext fun i => by
            simpa only [PMF.bind_map, Function.comp_def] using
              ih (BitVec.ofFin i)
                ⟨st.tCache, Function.update st.h2Cache w (some (BitVec.ofFin i)), w :: st.h2Log⟩
                (by dsimp only; rw [Function.update_of_ne (Ne.symm hw), hz]))

private theorem advantage_bind_fintype_le_sum {α : Type*} [Fintype α] (ν : PMF α)
    (f g : α → Game) (b : α → ℝ) (hb : ∀ a, (Game.advantage (f a) (g a) : ℝ) ≤ b a) :
    (Game.advantage (ν.bind f) (ν.bind g) : ℝ) ≤ ∑ a, (ν a).toReal * b a := by
  rw [Game.coe_advantage]
  simp only [Game.coe_succProbability, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)),
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)),
    tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hb a) ENNReal.toReal_nonneg

/-- Rewrites `bfSelectiveToDBDH` at a fixed `z` via a pre-sampled mask `u ← BitVec len` and
`bfSimHandlerProg`. -/
private theorem bfSelectiveToDBDH_eq_presampled (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (w₁ : P.G₁.Carrier d) (z : P.GT.Carrier d) :
    bfSelectiveToDBDH P d len A bit u₀ u₁ v₀ w₁ z =
      (unifBitVec len).bind fun u =>
        ((OracleComp.interpret (withCoins (bfSimHandlerProg P d len A.target u₀ v₀ z u))
          (A.choose u₁ >>= fun out₁ =>
            A.guess out₁.2.2 (w₁, (if bit then out₁.2.1 else out₁.1) ^^^ u))).run
          (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len)).map Prod.fst := by
  simp only [bfSelectiveToDBDH, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.run_interpret_bind, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind]
  have hpre := bfSimHandler_presample_h2 P d len A.target u₀ v₀ z (A.choose u₁)
    (BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len) rfl
  let st₀ := BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len
  trans (((OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀)) (A.choose u₁)).run
    st₀).bind
      fun out₁ => (answer (fun _ => unifBitVec len) z out₁.2.h2Cache).map
        fun ⟨u, c2'⟩ => (out₁.1, u, (⟨out₁.2.tCache, c2', out₁.2.h2Log⟩ : BFSimState ..))).bind
    fun ⟨res₁, u, st₁⟩ => ((OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀))
      (A.guess res₁.2.2 (w₁, (if bit then res₁.2.1 else res₁.1) ^^^ u))).run st₁).map Prod.fst
  · simp only [st₀, BFSimState.empty, PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
  · rw [← hpre, PMF.bind_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [PMF.bind_map]
    refine congrArg _ (funext fun out₁ => ?_)
    have hmap := bfSimHandlerProg_map_update P d len A.target u₀ v₀ z u
      (A.guess out₁.1.2.2 (w₁, (if bit then out₁.1.2.1 else out₁.1.1) ^^^ u)) out₁.2
    dsimp only [Function.comp_def]; rw [← hmap, PMF.map_comp]; rfl

/-- Distance between `bfSelectiveToDBDH` at a fixed `z` and `bfIdealRandomGame` is bounded by the
probability that `bfIdealRandomGame` logs `z` as an `H₂` query. -/
private theorem advantage_bfSelectiveToDBDH_ideal_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (bit : Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (w₁ : P.G₁.Carrier d) (z : P.GT.Carrier d) :
    (Game.advantage
      (bfSelectiveToDBDH P d len A bit u₀ u₁ v₀ w₁ z)
      ((bfIdealRandomGame P d len A bit u₀ u₁ v₀ w₁).map Prod.fst) : ℝ) ≤
    ((bfIdealRandomGame P d len A bit u₀ u₁ v₀ w₁).toOuterMeasure {p | z ∈ p.2}).toReal := by
  let combined (u : BitVec len) :
      ProbOracleComp (BFOracleResp (P.G₀.Carrier d) len (ID := ID) (GT := P.GT.Carrier d)) Bool :=
    A.choose u₁ >>= fun out₁ => A.guess out₁.2.2 (w₁, (if bit then out₁.2.1 else out₁.1) ^^^ u)
  let st₀ := BFSimState.empty ID (P.GT.Carrier d) (P.G₀.order d) len
  have hideal : bfIdealRandomGame P d len A bit u₀ u₁ v₀ w₁ =
      (unifBitVec len).bind fun u =>
        ((OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀)) (combined u)).run
          st₀).map
          fun out => (out.1, out.2.h2Log) := by
    simp only [bfIdealRandomGame, combined, st₀, OracleComp.run_interpret_bind,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind]
    rw [PMF.bind_comm]; rfl
  rw [bfSelectiveToDBDH_eq_presampled, hideal, PMF.map_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.toOuterMeasure_bind_apply]
  simp_rw [PMF.map_comp, Function.comp_def, PMF.toOuterMeasure_map_apply]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))), tsum_fintype]
  simp_rw [ENNReal.toReal_mul]
  refine advantage_bind_fintype_le_sum _ _ _ _ fun i => ?_
  let u := BitVec.ofFin i
  have hub := (bfSimHandler_untilBad P d len A.target u₀ v₀ z u).abs_sub_le (combined u) st₀
    (fun out => PMF.pure out.1) true
  rw [(bfSimHandler_untilBad P d len A.target u₀ v₀ z u).bad_eq (combined u) st₀] at hub
  change _ ≤ (((OracleComp.interpret (withCoins (bfSimHandler P d len A.target u₀ v₀))
    (combined u)).run
    st₀).toOuterMeasure {x | z ∈ x.2.h2Log}).toReal
  simpa only [Game.coe_advantage, Game.coe_succProbability, PMF.map, Function.comp_def,
    combined, st₀] using hub

/-- Averaging `μ.toOuterMeasure {p | e • gT ∈ p.2}` over uniform `e : ZMod q` gives at most `Q / q`
whenever every supported log has length at most `Q` and `(· • gT)` is injective. -/
private theorem sum_uniform_hit_log_le {GT : Type} [AddCommGroup GT] {q : ℕ} [NeZero q]
    [Module (ZMod q) GT] (gT : GT) (hgT : Function.Injective fun e : ZMod q => e • gT)
    (μ : PMF (Bool × List GT)) (Q : ℕ) (hlen : ∀ p ∈ μ.support, p.2.length ≤ Q) :
    (∑ e : ZMod q, (PMF.uniformOfFintype (ZMod q) e).toReal *
      (μ.toOuterMeasure {p | e • gT ∈ p.2}).toReal) ≤ (Q : ℝ) / q := by
  classical
  have hcard (log : List GT) (hlog : log.length ≤ Q) :
      (Finset.univ.filter fun e : ZMod q => e • gT ∈ log).card ≤ Q := by
    rw [← Finset.card_image_of_injective _ hgT]
    refine (Finset.card_le_card fun x hx => ?_).trans ((List.toFinset_card_le log).trans hlog)
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
  have hsum_enn : (∑' e : ZMod q, PMF.uniformOfFintype (ZMod q) e *
      μ.toOuterMeasure {p | e • gT ∈ p.2}) ≤ (Q : ℝ≥0∞) / q := by
    have hexp (e : ZMod q) : μ.toOuterMeasure {p | e • gT ∈ p.2} =
        ∑' p, if e • gT ∈ p.2 then μ p else 0 := by
      rw [PMF.toOuterMeasure_apply]; congr 1; funext p; simp [Set.indicator_apply]
    simp_rw [hexp, ← ENNReal.tsum_mul_left]
    rw [tsum_comm, ← one_mul ((Q : ℝ≥0∞) / q), ← PMF.tsum_coe μ, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ μ.support
    · rw [tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, ZMod.card, mul_ite, mul_zero, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [show (Finset.card _ : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * μ p) =
        μ p * ((Finset.card _ : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard p.2 (hlen p hp)) zero_le) zero_le
    · simp [show μ p = 0 by rwa [PMF.mem_support_iff, not_not] at hp]
  have hr := ENNReal.toReal_mono
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top Q) (by exact_mod_cast NeZero.ne q)) hsum_enn
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))), tsum_fintype] at hr
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast] using hr

/-- Distance between the random Decision BDH world of `bfSelectiveToDBDH` and `bfIdealRandomGame`
is at most `(Q₁ + Q₂) / q`. -/
private theorem advantage_dbdhRandom_ideal_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len Q₁ Q₂ : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (hQ₁ : ∀ mpk, h2QueryBound (A.choose mpk) Q₁)
    (hQ₂ : ∀ st ct, h2QueryBound (A.guess st ct) Q₂) (b : Bool) :
    (Game.advantage
      (bfDBDHRandGame P d (bfSelectiveToDBDH P d len A b))
      (do
        let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let b₀ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let c ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        (bfIdealRandomGame P d len A b (a • P.G₀.generator d) (a • P.G₁.generator d)
          (b₀ • P.G₀.generator d) (c • P.G₁.generator d)).map Prod.fst) : ℝ) ≤
      ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) := by
  refine NNReal.coe_le_coe.mpr (show Game.advantage _ _ ≤
      ⟨((Q₁ + Q₂ : ℕ) : ℝ) / P.G₀.order d, by positivity⟩ from
    Game.advantage_bind_le_nnreal _ _ _ fun a =>
      Game.advantage_bind_le_nnreal _ _ _ fun b₀ =>
        Game.advantage_bind_le_nnreal _ _ _ fun c => NNReal.coe_le_coe.mp ?_)
  let μ := bfIdealRandomGame P d len A b (a • P.G₀.generator d) (a • P.G₁.generator d)
    (b₀ • P.G₀.generator d) (c • P.G₁.generator d)
  change (Game.advantage _ (μ.map Prod.fst) : ℝ) ≤ (Q₁ + Q₂ : ℕ) / P.G₀.order d
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) (μ.map Prod.fst)]
  refine (advantage_bind_fintype_le_sum _ _ _ _ fun e =>
    advantage_bfSelectiveToDBDH_ideal_le P d len A b (a • P.G₀.generator d)
      (a • P.G₁.generator d) (b₀ • P.G₀.generator d) (c • P.G₁.generator d)
      (e • P.GT.generator d)).trans
    (sum_uniform_hit_log_le (q := P.G₀.order d) (P.GT.generator d)
      (P.GT.toFamily.smul_generator_injective d) μ (Q₁ + Q₂) fun p hp => ?_)
  simp only [μ, bfIdealRandomGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  rcases hp with ⟨out₁, hout₁, _, -, out₂, hout₂, rfl⟩
  have h1 := bfSimHandler_h2Log_length_le P d len A.target (a • P.G₀.generator d)
    (b₀ • P.G₀.generator d) _ Q₁ (hQ₁ _) _ _ hout₁
  have h2 := bfSimHandler_h2Log_length_le P d len A.target (a • P.G₀.generator d)
    (b₀ • P.G₀.generator d) _ Q₂ (hQ₂ _ _) _ _ hout₂
  simp only [BFSimState.empty, List.length_nil, zero_add] at h1; dsimp only; omega

/-- **Fixed-group concrete selective-ID random-oracle reduction step for Basic Boneh–Franklin IBE**
(concrete distribution-level reduction step toward [BonehShoup2023], Section 15.6.3, Theorem 15.6,
pp. 649–650, and [BonehFranklin2003], Section 4.1, Theorem 4.1; cf. Attack Game 15.7, p. 648, and
Attack Game 15.8, p. 649): for any randomized (`ProbOracleComp`) selective-ID adversary `A` making
at most `Q₁` queries to `H₂` in `choose` and `Q₂` queries to `H₂` in `guess` (alongside arbitrary
private coin draws, `H₁` queries, and non-target private-key extraction queries), the fixed-group
distinguishing advantage between `bfSelectiveROMGame` at `false` and `true` is at most the sum of
the two fixed-group `PMF`-level Decision BDH distinguishing advantages of `bfSelectiveToDBDH`
(`bfDBDHRealGame` vs. `bfDBDHRandGame` at `bit = false` and `bit = true`) plus
`2 * (Q₁ + Q₂) / q`. No asymptotic `PairingGroupFamily.DecisionBDH` security theorem or
`PairingGroupFamily.DBDHDistinguisher.IsPPT` efficiency witness is proved here. -/
theorem bfSelectiveROMAdvantage_le_dbdh_add (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ID State : Type} [DecidableEq ID] (len Q₁ Q₂ : ℕ)
    (A : BFSelectiveAdversary ID (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) State len)
    (hQ₁ : ∀ mpk, h2QueryBound (A.choose mpk) Q₁)
    (hQ₂ : ∀ st ct, h2QueryBound (A.guess st ct) Q₂) :
    (Game.advantage (bfSelectiveROMGame P d len A false)
      (bfSelectiveROMGame P d len A true) : ℝ) ≤
    (Game.advantage (bfDBDHRealGame P d (bfSelectiveToDBDH P d len A false))
      (bfDBDHRandGame P d (bfSelectiveToDBDH P d len A false)) : ℝ) +
    (Game.advantage (bfDBDHRealGame P d (bfSelectiveToDBDH P d len A true))
      (bfDBDHRandGame P d (bfSelectiveToDBDH P d len A true)) : ℝ) +
    2 * ((Q₁ + Q₂ : ℕ) : ℝ) / (P.G₀.order d : ℝ) := by
  let real (b : Bool) := bfDBDHRealGame P d (bfSelectiveToDBDH P d len A b)
  let rand (b : Bool) := bfDBDHRandGame P d (bfSelectiveToDBDH P d len A b)
  let ideal (b : Bool) : Game := do
    let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let b₀ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let c ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    (bfIdealRandomGame P d len A b (a • P.G₀.generator d) (a • P.G₁.generator d)
      (b₀ • P.G₀.generator d) (c • P.G₁.generator d)).map Prod.fst
  have hideal_eq : ideal false = ideal true := by
    simp only [ideal, bfIdealRandomGame_false_eq_true]
  rw [← eval_dbdhReal_bfSelectiveToDBDH P d len A false,
    ← eval_dbdhReal_bfSelectiveToDBDH P d len A true]
  have ht1 : (Game.advantage (real false) (real true) : ℝ) ≤
      (Game.advantage (real false) (rand false) : ℝ) +
      (Game.advantage (rand false) (real true) : ℝ) := by
    exact_mod_cast Game.advantage_triangle ..
  have ht2 : (Game.advantage (rand false) (real true) : ℝ) ≤
      (Game.advantage (rand false) (ideal false) : ℝ) +
      (Game.advantage (ideal true) (real true) : ℝ) := by
    rw [← hideal_eq]; exact_mod_cast Game.advantage_triangle ..
  have ht3 : (Game.advantage (ideal true) (real true) : ℝ) ≤
      (Game.advantage (rand true) (ideal true) : ℝ) +
      (Game.advantage (real true) (rand true) : ℝ) := by
    rw [Game.advantage_comm (rand true), Game.advantage_comm (real true)]
    exact_mod_cast Game.advantage_triangle ..
  have hb0 := advantage_dbdhRandom_ideal_le P d len Q₁ Q₂ A hQ₁ hQ₂ false
  have hb1 := advantage_dbdhRandom_ideal_le P d len Q₁ Q₂ A hQ₁ hQ₂ true
  linarith [show 2 * ((Q₁ + Q₂ : ℕ) : ℝ) / P.G₀.order d =
    (Q₁ + Q₂ : ℕ) / P.G₀.order d + (Q₁ + Q₂ : ℕ) / P.G₀.order d by ring]

end SelectiveROM

end Cslib.Crypto
