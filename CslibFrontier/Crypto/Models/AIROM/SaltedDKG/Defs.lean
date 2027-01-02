/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Random-Oracle DKG Derived-Session-Key Secrecy: Definitions and Experiments

Defines the salted random-oracle derived-session-key secrecy experiments and `AI-ROM` games for
threshold Feldman/Pedersen DKG against a static corrupt coalition `I` of `< t` parties
(`t = params.threshold + 1`, `I.card <= params.threshold`), given a qualified dealer set `Q`
containing a designated honest dealer `hStar in Q \ I`.

The random oracle has domain `SaltedDKGDomain Salt F Info := Salt x F x Info` and codomain `Out`.
From the DKG joint secret key `sk = sum j in Q, s_j : F`, public salt `a : Salt`, and
adversary-chosen session context `info : Info`, the derived session key is `K = H (a, sk, info)`.

Each dealer `j in Q` produces:
* A Feldman commitment vector `feldCommit j : Fin (params.threshold + 1) -> G`.
* A Pedersen commitment vector `pedCommit j : Fin (params.threshold + 1) -> G` (with `h = 0`
  recovering pure Feldman commitments).
* Corrupt coalition `I`'s secret value and blinding share pairs.

Both static corrupt dealers `j in Q inter I` (`corrupt`) and extra honest dealers
`j in Q \ (I union {hStar})` (`extra`) are fixed `DealerCoins` parameters in this module
(representing the conditioned
fixed-`extra` experiments; fixing `corrupt` is justified by
`Shamir.Feldman.existsUnique_poly_of_verified` whenever `g != 0` and honest parties form an
authorized set, and because every downstream upper bound holds uniformly for every `extra`,
averaging over uniform independent `extra` coins preserves every bound). All games are
parameterized by `hStar` and `Q` (with no `Classical.choose`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDKG.SaltedDKGDomain`: random-oracle domain `Salt x F x Info`.
* `Cslib.Crypto.AIROM.SaltedDKG.DKGView`, `Cslib.Crypto.AIROM.SaltedDKG.SaltedDKGChallenge`,
  `Cslib.Crypto.AIROM.SaltedDKG.SaltedDKGQuery`, `Cslib.Crypto.AIROM.SaltedDKG.SaltedDKGOnline`,
  `Cslib.Crypto.AIROM.SaltedDKG.SaltedDKGAdversary`: adversary view and interface types.
* `Cslib.Crypto.AIROM.SaltedDKG.dkgViewOf`, `Cslib.Crypto.AIROM.SaltedDKG.dkgViewSim`:
  real and trapdoor-free DLog-simulated DKG transcript builders.
* `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGRealExp`,
  `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGHitExp`,
  `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGDLogExp`: real, ideal, blind secret-key-hitting, and
  trapdoor-free discrete-log target experiments.
* `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGRealGame`,
  `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGIdealGame`,
  `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGHitGame`,
  `Cslib.Crypto.AIROM.SaltedDKG.saltedDKGDLogGame`: corresponding `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGRealExp`,
  `Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGIdealExp`,
  `Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGHitExp`,
  `Cslib.Crypto.AIROM.SaltedDKG.isQueryBounded_saltedDKGDLogExp`: query-count bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedDKG

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG (DealerCoins)
open Cslib.Crypto.Protocols.Threshold.DKG.GJKR (newDKGPublicKey)

/-! ### Domain, View, and Adversary Interfaces -/

/-- Random-oracle domain `Salt x F x Info` deriving session keys `H (a, sk, info)`. -/
public abbrev SaltedDKGDomain (Salt F Info : Type) : Type :=
  Salt × F × Info

/-- Static corrupt coalition `I`'s full view of a qualified Feldman/Pedersen DKG transcript:
public salt, qualified dealer set, joint public key, per-dealer Feldman and Pedersen commitments,
and corrupt parties' share pairs from every dealer. -/
public structure DKGView (F Party G Salt : Type) [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) where
  /-- Public per-execution salt. -/
  salt : Salt
  /-- Qualified dealer set `Q`. -/
  qualified : Finset Party
  /-- Joint Feldman public key `sum j in Q, feldCommits j 0`. -/
  publicKey : G
  /-- Per-dealer Phase-2 Feldman commitment vectors (for `j in Q`, else `0`). -/
  feldCommits : Party → Fin (params.threshold + 1) → G
  /-- Per-dealer Phase-1 Pedersen commitment vectors (for `j in Q`, else `0`). -/
  pedCommits : Party → Fin (params.threshold + 1) → G
  /-- Corrupt coalition `I`'s value shares from each dealer `j`. -/
  corruptValShares : Party → I → F
  /-- Corrupt coalition `I`'s blinding shares from each dealer `j`. -/
  corruptBlindShares : Party → I → F

/-- Per-round input handed to a two-stage salted DKG derived-key adversary. -/
public structure SaltedDKGChallenge (F Party G Salt Out State : Type) [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) where
  /-- Corrupt coalition's static DKG transcript view. -/
  view : DKGView F Party G Salt params I
  /-- Saved adversary state and derived session key (on round 2). -/
  reply : Option (State × Out)

/-- Action emitted by a salted DKG derived-key adversary: request derivation on session context
`info` passing `nextState`, or output a distinguishing bit `b`. -/
public inductive SaltedDKGQuery (Info State : Type) where
  /-- Request the derived session key for session context `info`. -/
  | derive (info : Info) (nextState : State)
  /-- Halt with distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Online callback for a two-stage salted DKG derived-key adversary. -/
public abbrev SaltedDKGOnline (F Party G Salt Info Out State : Type) [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) : Type :=
  SaltedDKGChallenge F Party G Salt Out State params I →
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) (SaltedDKGQuery Info State)

/-- `(S, T)`-`AI-ROM` adversary for salted DKG derived-key secrecy and DLog extraction games. -/
public abbrev SaltedDKGAdversary (F Party G Salt Info Out State : Type) [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (I : Finset Party) (S : ℕ) : Type :=
  AIROMAdversary (SaltedDKGDomain Salt F Info) Out S
    (SaltedDKGChallenge F Party G Salt Out State params I) (SaltedDKGQuery Info State)

/-! ### Real and Trapdoor-Free Simulated DKG Views -/

section Views

variable {F Party G Salt : Type} [Field F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]

/-- Assemble the coins of all dealers in `Q`: `hStar` uses `honest`, other honest dealers
`j not in I` use `extra j`, and corrupt dealers `j in I` use `corrupt j`. -/
@[expose] public def dkgAllCoins (params : Shamir.Params F Party) (I : Finset Party) (hStar : Party)
    (corrupt extra : Party → DealerCoins params) (honest : DealerCoins params) (j : Party) :
    DealerCoins params :=
  if j = hStar then honest else if j ∈ I then corrupt j else extra j

/-- Real DKG transcript view for static corrupt coalition `I`, qualified set `Q`, and dealer
coins `coins`. -/
@[expose] public noncomputable def dkgViewOf (params : Shamir.Params F Party) (I Q : Finset Party)
    (g h : G) (a : Salt) (coins : Party → DealerCoins params) :
    DKGView F Party G Salt params I :=
  let feldCommits j := if j ∈ Q then
      Shamir.Feldman.commit params g (coins j).secretTail (coins j).secret
    else 0
  let pedCommits j := if j ∈ Q then
      Shamir.Pedersen.commit params g h (coins j).secretTail (coins j).secret
        (coins j).blindTail (coins j).blind
    else 0
  { salt := a
    qualified := Q
    publicKey := newDKGPublicKey Q feldCommits
    feldCommits := feldCommits
    pedCommits := pedCommits
    corruptValShares := fun j i => if j ∈ Q then
        Shamir.share params (coins j).secretTail (coins j).secret i.val else 0
    corruptBlindShares := fun j i => if j ∈ Q then
        Shamir.share params (coins j).blindTail (coins j).blind i.val else 0 }

/-- Trapdoor-free simulated DKG transcript view given only the target joint public key `pkStar`
(never the joint secret `skStar`), coalition `J supseteq I` shares `sigma_J : J -> F` for the
designated honest dealer `hStar`, and `hStar`'s Pedersen blinding coins `(b0, r_b)`. -/
@[expose] public noncomputable def dkgViewSim (params : Shamir.Params F Party)
    (I J Q : Finset Party) (hIJ : I ⊆ J) (hStar : Party) (g h : G) (a : Salt)
    (corrupt extra : Party → DealerCoins params) (pkStar : G) (σ_J : J → F)
    (b₀ : F) (r_b : Shamir.Randomness params) : DKGView F Party G Salt params I :=
  let rest j := if j ∈ I then corrupt j else extra j
  let pkRest : G := ∑ j ∈ Q.erase hStar, (rest j).secret • g
  let feldStar := Shamir.Feldman.interpCoeffCommitOfShares params g J (pkStar - pkRest) σ_J
  let pedStar := feldStar + Shamir.Feldman.commit params h r_b b₀
  let feldCommits j := if j ∈ Q then
      if j = hStar then feldStar
      else Shamir.Feldman.commit params g (rest j).secretTail (rest j).secret
    else 0
  let pedCommits j := if j ∈ Q then
      if j = hStar then pedStar
      else Shamir.Pedersen.commit params g h (rest j).secretTail (rest j).secret
        (rest j).blindTail (rest j).blind
    else 0
  { salt := a
    qualified := Q
    publicKey := pkStar
    feldCommits := feldCommits
    pedCommits := pedCommits
    corruptValShares := fun j i => if j ∈ Q then
        if j = hStar then σ_J ⟨i.val, hIJ i.property⟩
        else Shamir.share params (rest j).secretTail (rest j).secret i.val
      else 0
    corruptBlindShares := fun j i => if j ∈ Q then
        if j = hStar then Shamir.share params r_b b₀ i.val
        else Shamir.share params (rest j).blindTail (rest j).blind i.val
      else 0 }

/-- Sum of all non-`hStar` qualified dealers' secret contributions. -/
@[expose] public def dkgRestSecret (params : Shamir.Params F Party) (I Q : Finset Party)
    (hStar : Party) (corrupt extra : Party → DealerCoins params) : F :=
  ∑ j ∈ Q.erase hStar, (if j ∈ I then corrupt j else extra j).secret

/-- The joint secret `sum j in Q, (dkgAllCoins ... honest j).secret` equals
`honest.secret + rest`. -/
public theorem dkgJointSecret_allCoins (params : Shamir.Params F Party) (I Q : Finset Party)
    {hStar : Party} (hhStarQ : hStar ∈ Q) (corrupt extra : Party → DealerCoins params)
    (honest : DealerCoins params) :
    (∑ j ∈ Q, (dkgAllCoins params I hStar corrupt extra honest j).secret) =
      honest.secret + dkgRestSecret params I Q hStar corrupt extra := by
  rw [← Finset.add_sum_erase Q _ hhStarQ]
  simp only [dkgAllCoins, ↓reduceIte, dkgRestSecret]
  refine congrArg (honest.secret + ·) (Finset.sum_congr rfl fun j hj => ?_)
  simp [Finset.ne_of_mem_erase hj]

/-- On honest shares `sigma_J = fun l => share params r_a a0 l.val` with `a0 = skStar - rest` and
`params.threshold <= J.card`, `dkgViewSim` reproduces `dkgViewOf` identically (without `skStar`). -/
public theorem dkgViewSim_eq_dkgViewOf (params : Shamir.Params F Party) (I J Q : Finset Party)
    (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (a : Salt) (corrupt extra : Party → DealerCoins params)
    (skStar : F) (r_a : Shamir.Randomness params) (b₀ : F) (r_b : Shamir.Randomness params) :
    let a₀ := skStar - dkgRestSecret params I Q hStar corrupt extra
    dkgViewSim params I J Q hIJ hStar g h a corrupt extra (skStar • g)
      (fun l => Shamir.share params r_a a₀ l.val) b₀ r_b =
    dkgViewOf params I Q g h a (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩) := by
  intro a₀
  have hsub : skStar • g - ∑ j ∈ Q.erase hStar, (if j ∈ I then corrupt j else extra j).secret • g =
      a₀ • g := by
    simp only [a₀, dkgRestSecret, sub_smul, Finset.sum_smul]
  have hstar : Shamir.Feldman.interpCoeffCommitOfShares params g J
      (skStar • g - ∑ j ∈ Q.erase hStar, (if j ∈ I then corrupt j else extra j).secret • g)
      (fun l => Shamir.share params r_a a₀ l.val) =
      Shamir.Feldman.commit params g r_a a₀ := by
    rw [hsub]
    exact Shamir.Feldman.interpCoeffCommitOfShares_eq_commit params g hJ a₀ r_a
  have hpk : newDKGPublicKey Q (fun j => if j ∈ Q then
      Shamir.Feldman.commit params g
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secretTail
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secret else 0) =
      skStar • g := by
    calc _ = ∑ j ∈ Q,
          (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secret • g := by
          exact Finset.sum_congr rfl fun j hj => by simp [hj]
      _ = (∑ j ∈ Q,
          (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secret) • g := by
          rw [Finset.sum_smul]
      _ = skStar • g := by
          rw [dkgJointSecret_allCoins params I Q hhStarQ, show a₀ + _ = skStar by
            simp [a₀]]
  have hfeld : ∀ j, (if j ∈ Q then
      if j = hStar then Shamir.Feldman.commit params g r_a a₀
      else Shamir.Feldman.commit params g (if j ∈ I then corrupt j else extra j).secretTail
        (if j ∈ I then corrupt j else extra j).secret else 0) =
      (if j ∈ Q then Shamir.Feldman.commit params g
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secretTail
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secret else 0) :=
    fun j => by by_cases hj : j = hStar <;> simp [dkgAllCoins, hj]
  have hped : ∀ j, (if j ∈ Q then
      if j = hStar then
        Shamir.Feldman.commit params g r_a a₀ + Shamir.Feldman.commit params h r_b b₀
      else Shamir.Pedersen.commit params g h (if j ∈ I then corrupt j else extra j).secretTail
        (if j ∈ I then corrupt j else extra j).secret
        (if j ∈ I then corrupt j else extra j).blindTail
        (if j ∈ I then corrupt j else extra j).blind else 0) =
      (if j ∈ Q then Shamir.Pedersen.commit params g h
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secretTail
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).secret
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).blindTail
        (dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩ j).blind else 0) :=
    fun j => by by_cases hj : j = hStar <;> simp [dkgAllCoins, Shamir.Pedersen.commit, hj]
  simp only [dkgViewSim, dkgViewOf, hstar, hpk]
  congr 1
  · exact funext hfeld
  · exact funext hped
  · exact funext fun j => funext fun i => by by_cases hj : j = hStar <;> simp [dkgAllCoins, hj]
  · exact funext fun j => funext fun i => by by_cases hj : j = hStar <;> simp [dkgAllCoins, hj]

end Views

/-! ### Derived-Session-Key Secrecy, Blind-Hit, and Trapdoor-Free DLog Experiments -/

section Experiments

variable {F Party G Salt Info Out State : Type}
  [Field F] [Fintype F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt]
  [Fintype Out] [Nonempty Out]

/-- Two-stage real derived-session-key continuation for fixed salt `a`, joint secret `sk`, and
transcript view `view`: answers `.derive info st'` with `H (a, sk, info)`. -/
@[expose] public def saltedDKGRealBody (params : Shamir.Params F Party) (I : Finset Party)
    (a : Salt) (sk : F) (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool := do
  match ← B ⟨view, none⟩ with
  | .guess b => pure b
  | .derive info st' =>
    let key ← ProbOracleComp.query (a, sk, info)
    match ← B ⟨view, some (st', key)⟩ with
    | .guess b => pure b
    | .derive _ _ => pure false

/-- Two-stage ideal derived-session-key continuation: answers `.derive info st'` with a fresh
uniform `u <- $^t Out`. -/
@[expose] public noncomputable def saltedDKGIdealBody (params : Shamir.Params F Party)
    (I : Finset Party) (view : DKGView F Party G Salt params I)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool := do
  match ← B ⟨view, none⟩ with
  | .guess b => pure b
  | .derive _ st' =>
    let u ← ProbOracleComp.sample ($ᵗ Out)
    match ← B ⟨view, some (st', u)⟩ with
    | .guess b => pure b
    | .derive _ _ => pure false

/-- Two-stage blind-hitting continuation: runs both rounds with `logHandler` (answering `.derive`
with uniform `u <- $^t Out`) and accepts iff any logged query satisfies `pred q`. -/
@[expose] public noncomputable def saltedDKGLogBody (params : Shamir.Params F Party)
    (I : Finset Party) (view : DKGView F Party G Salt params I)
    (pred : SaltedDKGDomain Salt F Info → Bool)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool := do
  let (resp₁, log₁) ← (simulateState logHandler (B ⟨view, none⟩)).run []
  match resp₁ with
  | .guess _ => pure (log₁.any fun (q, _) => pred q)
  | .derive _ st' =>
    let u ← ProbOracleComp.sample ($ᵗ Out)
    let (_, log₂) ← (simulateState logHandler (B ⟨view, some (st', u)⟩)).run log₁
    pure (log₂.any fun (q, _) => pred q)

/-- Real salted DKG derived-session-key experiment: samples salt `a` and `hStar`'s dealing coins
`(a0, r_a, b0, r_b)`, sets `sk := sum j in Q, (coins j).secret`, and runs `saltedDKGRealBody`. -/
@[expose] public noncomputable def saltedDKGRealExp (params : Shamir.Params F Party)
    (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let a₀ ← ProbOracleComp.sample ($ᵗ F)
  let r_a ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let b₀ ← ProbOracleComp.sample ($ᵗ F)
  let r_b ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let coins := dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩
  let sk := ∑ j ∈ Q, (coins j).secret
  let view := dkgViewOf params I Q g h a coins
  saltedDKGRealBody params I a sk view B

/-- Ideal salted DKG derived-session-key experiment: identical transcript distribution to
`saltedDKGRealExp`, with derived key replaced by an independent uniform `u <- $^t Out`. -/
@[expose] public noncomputable def saltedDKGIdealExp (params : Shamir.Params F Party)
    (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let a₀ ← ProbOracleComp.sample ($ᵗ F)
  let r_a ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let b₀ ← ProbOracleComp.sample ($ᵗ F)
  let r_b ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let coins := dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩
  let view := dkgViewOf params I Q g h a coins
  saltedDKGIdealBody params I view B

/-- Blind secret-key-hitting experiment: accepts iff `B` queries the RO at `(a, sk, info')` for
some `info' : Info` (where `sk := sum j in Q, (coins j).secret`) while receiving an independent
uniform session key `u <- $^t Out`. -/
@[expose] public noncomputable def saltedDKGHitExp [DecidableEq Salt] [DecidableEq F]
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let a₀ ← ProbOracleComp.sample ($ᵗ F)
  let r_a ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let b₀ ← ProbOracleComp.sample ($ᵗ F)
  let r_b ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let coins := dkgAllCoins params I hStar corrupt extra ⟨a₀, r_a, b₀, r_b⟩
  let sk := ∑ j ∈ Q, (coins j).secret
  let view := dkgViewOf params I Q g h a coins
  saltedDKGLogBody params I view (fun ⟨a', sk', _⟩ => decide (a' = a ∧ sk' = sk)) B

/-- Trapdoor-free discrete-log target experiment: given only `pkStar = skStar * g` (never
`skStar`), simulates `hStar`'s Feldman/Pedersen view via `dkgViewSim` from uniform shares
`sigma_J : J -> F`, runs `B` with `logHandler` and uniform `u <- $^t Out`, and accepts iff any
logged query `(a', x, _)` satisfies `a' = a and x * g = pkStar`. Carries no adversary efficiency
class or reduction efficiency witness (tracked in #25914), so bounding it directly is an
intermediate reduction step rather than a standalone computational DLog hardness assumption. -/
@[expose] public noncomputable def saltedDKGDLogExp [DecidableEq Salt] [DecidableEq G]
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J) (hStar : Party)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    (B : SaltedDKGOnline F Party G Salt Info Out State params I) :
    ProbOracleComp (fun _ : SaltedDKGDomain Salt F Info => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skStar ← ProbOracleComp.sample ($ᵗ F)
  let pkStar := skStar • g
  let σ_J ← ProbOracleComp.sample ($ᵗ (J → F))
  let b₀ ← ProbOracleComp.sample ($ᵗ F)
  let r_b ← ProbOracleComp.sample ($ᵗ Shamir.Randomness params)
  let view := dkgViewSim params I J Q hIJ hStar g h a corrupt extra pkStar σ_J b₀ r_b
  saltedDKGLogBody params I view (fun ⟨a', x, _⟩ => decide (a' = a ∧ x • g = pkStar)) B

section Games

variable [DecidableEq Salt] [DecidableEq F] [Fintype Info] [DecidableEq Info]

/-- The `AI-ROM` real derived-session-key game for salted Feldman/Pedersen DKG. -/
@[expose] public noncomputable def saltedDKGRealGame {S : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S) : Game :=
  airomGame (saltedDKGRealExp params I Q hStar g h corrupt extra) A

/-- The `AI-ROM` ideal derived-session-key game for salted Feldman/Pedersen DKG. -/
@[expose] public noncomputable def saltedDKGIdealGame {S : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S) : Game :=
  airomGame (saltedDKGIdealExp params I Q hStar g h corrupt extra) A

/-- The `AI-ROM` blind secret-key-hitting game for salted Feldman/Pedersen DKG. -/
@[expose] public noncomputable def saltedDKGHitGame {S : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S) : Game :=
  airomGame (saltedDKGHitExp params I Q hStar g h corrupt extra) A

/-- The `AI-ROM` trapdoor-free DLog target game for salted Feldman/Pedersen DKG (carries no
adversary efficiency class or reduction efficiency certificate; see #25914). -/
@[expose] public noncomputable def saltedDKGDLogGame [DecidableEq G] {S : ℕ}
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J) (hStar : Party)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S) : Game :=
  airomGame (saltedDKGDLogExp params I J Q hIJ hStar g h corrupt extra) A

end Games

/-! ### Query Bounds -/

omit [Fintype Out] [Nonempty Out] in
/-- `saltedDKGRealExp` lifts a per-round `T`-query adversary to `2 * T + 1` oracle queries. -/
public theorem isQueryBounded_saltedDKGRealExp {T : ℕ} (params : Shamir.Params F Party)
    (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDKGRealExp params I Q hStar g h corrupt extra B).IsQueryBounded (2 * T + 1) := by
  unfold saltedDKGRealExp saltedDKGRealBody
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + 1) fun a =>
    ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T + 1) fun a₀ =>
      ((IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind (m := 2 * T + 1) fun r_a =>
        ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T + 1) fun b₀ =>
          ((IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind (m := 2 * T + 1) fun r_b =>
            ((hB _).bind (m := 1 + T) fun
              | .guess b => .pure b (1 + T)
              | .derive info st' =>
                (IsQueryBounded.query (a, _, info)).bind fun key =>
                  ((hB _).bind (m := 0) fun
                    | .guess b => .pure b 0
                    | .derive _ _ => .pure false 0).mono (Nat.add_zero T).le).mono
              (by omega)).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedDKGIdealExp` lifts a per-round `T`-query adversary to `2 * T` oracle queries. -/
public theorem isQueryBounded_saltedDKGIdealExp {T : ℕ} (params : Shamir.Params F Party)
    (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDKGIdealExp params I Q hStar g h corrupt extra B).IsQueryBounded (2 * T) := by
  unfold saltedDKGIdealExp saltedDKGIdealBody
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T) fun _ =>
    ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T) fun _ =>
      ((IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind (m := 2 * T) fun _ =>
        ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T) fun _ =>
          ((IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind (m := 2 * T) fun _ =>
            ((hB _).bind (m := T) fun
              | .guess b => .pure b T
              | .derive _ _ =>
                ((IsQueryBounded.sample ($ᵗ Out)).bind (m := T) fun _ =>
                  ((hB _).bind (m := 0) fun
                    | .guess b => .pure b 0
                    | .derive _ _ => .pure false 0).mono (Nat.add_zero T).le).mono
                  (Nat.zero_add T).le).mono (by omega)).mono
            (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono
      (Nat.zero_add _).le).mono (Nat.zero_add _).le

omit [Fintype F] [DecidableEq Party] [AddCommGroup G] [Module F G] [Fintype Salt]
  [Nonempty Salt] in
private theorem isQueryBounded_saltedDKGLogBody {T : ℕ} (params : Shamir.Params F Party)
    (I : Finset Party) (view : DKGView F Party G Salt params I)
    (pred : SaltedDKGDomain Salt F Info → Bool)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDKGLogBody params I view pred B).IsQueryBounded (2 * T) := by
  unfold saltedDKGLogBody
  have h1 := simulateState_isQueryBounded logHandler isQueryBounded_logHandler (hB ⟨view, none⟩) []
  rw [one_mul] at h1
  refine (h1.bind (m := T) fun p => by
    rcases p with ⟨resp₁, log₁⟩
    cases resp₁ with
    | guess _ => exact .pure _ T
    | derive _ st' =>
      exact ((IsQueryBounded.sample ($ᵗ Out)).bind (m := T) fun u =>
        have h2 : ((simulateState logHandler (B ⟨view, some (st', u)⟩)).run log₁).IsQueryBounded
            T := by
          simpa [one_mul] using simulateState_isQueryBounded logHandler isQueryBounded_logHandler
            (hB ⟨view, some (st', u)⟩) log₁
        (h2.bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero T).le).mono
        (Nat.zero_add T).le).mono (by omega)

/-- `saltedDKGHitExp` lifts a per-round `T`-query adversary to `2 * T` oracle queries. -/
public theorem isQueryBounded_saltedDKGHitExp [DecidableEq Salt] [DecidableEq F] {T : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) (hStar : Party) (g h : G)
    (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDKGHitExp params I Q hStar g h corrupt extra B).IsQueryBounded (2 * T) := by
  unfold saltedDKGHitExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T) fun _ =>
    ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T) fun _ =>
      ((IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind (m := 2 * T) fun _ =>
        ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T) fun _ =>
          ((IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind (m := 2 * T) fun _ =>
            isQueryBounded_saltedDKGLogBody params I _ _ hB).mono
            (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono
      (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedDKGDLogExp` lifts a per-round `T`-query adversary to `2 * T` oracle queries. -/
public theorem isQueryBounded_saltedDKGDLogExp [DecidableEq Salt] [DecidableEq G] {T : ℕ}
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J) (hStar : Party)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    {B : SaltedDKGOnline F Party G Salt Info Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDKGDLogExp params I J Q hIJ hStar g h corrupt extra B).IsQueryBounded (2 * T) := by
  unfold saltedDKGDLogExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T) fun _ =>
    ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T) fun _ =>
      ((IsQueryBounded.sample ($ᵗ (J → F))).bind (m := 2 * T) fun _ =>
        ((IsQueryBounded.sample ($ᵗ F)).bind (m := 2 * T) fun _ =>
          ((IsQueryBounded.sample ($ᵗ Shamir.Randomness params)).bind (m := 2 * T) fun _ =>
            isQueryBounded_saltedDKGLogBody params I _ _ hB).mono
            (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono
      (Nat.zero_add _).le).mono (Nat.zero_add _).le

end Experiments

end Cslib.Crypto.AIROM.SaltedDKG
