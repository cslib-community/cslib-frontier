/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.PrefixUnpredictableZK
public import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# ROM Definition 3 Anonymity Model for VOLE-IHAT

Defines the classical random-oracle model (ROM) Definition 3 malicious-anchor anonymity experiment
for `voleIhatScheme` and bridges it cleanly to `VoleVitH.PrefixUnpredictableZK` (Definition 6
in [Katz2026MOLE], Section 2.2 and Section 3.2; background issuer-hiding anonymous credentials
context in [FlaminiEtAl2026]).

External random oracles `(Com, Tag, Derive)` are sampled eagerly up to show-counter cap `maxCtr`
(`RomDef3OracleTables`, `sampleRomDef3Oracles`), while the internal `Π_VitH` random oracle
`H : HQ → HOut` is implemented lazily via `Cslib.memoize` over uniform draws (supporting arbitrary
query domains `HQ` without finiteness assumptions on `HQ`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef3OracleTables`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef3OracleTables.toVoleOracles`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.sampleRomDef3Oracles`: finite random-oracle tables for
  `(Com, Tag, Derive)` up to show-limit cap `maxCtr`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef3ExtQuery`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3ExtReply`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef3Query`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3Reply`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RomDef3Adversary`: ROM Definition 3 adversary interface
  combining `H`, `(Com, Tag, Derive)`, and `Def3Query`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3HCost`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3ComCost`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3DeriveCost`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3RedeemCost`: per-channel query cost indicators.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.def3ValidBound`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def3ChallengeAdmissible`: shared show-bound and
  challenge-admissibility checks.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3RealHandler`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3WorldGame`: fixed-bit ROM Definition 3 anonymity
  experiment for `voleIhatScheme`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3RedeemViaProve`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3ChallengerHandler`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.romDef3ToPV`: translation of a ROM Definition 3 adversary
  into a `VoleVitH.PVSpec` program for Definition 6 (`VoleVitH.SatisfiesPrefixUnpredictableZK`).

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.isCostBounded_romDef3ToPV_prove`: any adversary making at
  most `qRedeem` regular `redeem` queries induces at most `qRedeem + 2` `OProve` queries
  (regardless of repeated `challenge` attempts).
* `Cslib.Crypto.AnonymousToken.VoleIHAT.isCostBounded_romDef3ToPV_ro`: `romDef3ToPV` preserves the
  adversary's `H`-query budget `qH'`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.eval_romDef3WorldGame_eq_bind_realPVGame`: exact
  distributional equivalence between `romDef3WorldGame` and averaging `VoleVitH.realPVGame` over
  `(tbl, key₀, key₁)`.

## Scope and model boundaries

* Models `(Com, Tag, Derive)` and internal `Π_VitH` oracle `H` as independent classical random
  oracles; concrete `Keccak-p[800, 12]` indifferentiability is out of scope.
* Client keys `(key₀, key₁)` are pre-sampled uniformly at setup (matching on-demand uniform
  sampling on each client's single `Request` query).
* Direct adversarial `Derive` queries at `ctr ≥ maxCtr` return `default` (matching
  `RomDef3OracleTables.toVoleOracles`), while all admissible redemptions and challenges satisfy
  `ctr < B ≤ maxCtr` under `hCap`.

## References

* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE], Section 2.2 and Section 3.2
  (IETF MOLE work with comments from Chris Patton).
* [A. Flamini et al., *Issuer-Hiding BBS-Based Anonymous Credentials without Policy
  Keys*][FlaminiEtAl2026], background issuer-hiding anonymous credentials context.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open scoped NNReal

/-! ### External random-oracle tables `(Com, Tag, Derive)` -/

section ExternalOracleModel

variable {Key ComDigest Salt Context Target Nullifier : Type}

/-- Eager random-oracle tables for `(Com, Tag, Derive)` on show counters `< maxCtr`. -/
structure RomDef3OracleTables (Key ComDigest Salt Context Target Nullifier : Type)
    (maxCtr : ℕ) where
  /-- Commitment oracle `Com : Key → ComDigest`. -/
  com : Key → ComDigest
  /-- Issuance tag oracle `Tag : ComDigest × Salt × Context → Target`. -/
  tag : ComDigest × Salt × Context → Target
  /-- Nullifier derivation oracle `Derive` on counters `ctr < maxCtr`. -/
  deriveFin : Key × Context × Fin maxCtr → Nullifier

/-- Extend finite `RomDef3OracleTables` to `VoleOracles` (defaulting counters `ctr ≥ maxCtr`). -/
def RomDef3OracleTables.toVoleOracles [Inhabited Nullifier] {maxCtr : ℕ}
    (t : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr) :
    VoleOracles Key ComDigest Salt Context Target Nullifier where
  com := t.com
  tag := t.tag
  derive := fun (k, ctx, ctr) =>
    if h : ctr < maxCtr then t.deriveFin (k, ctx, ⟨ctr, h⟩) else default

/-- Uniformly sample independent random-oracle tables `(Com, Tag, Derive)` for counters
`< maxCtr`. -/
noncomputable def sampleRomDef3Oracles
    (Key ComDigest Salt Context Target Nullifier : Type) (maxCtr : ℕ)
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
    [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Fintype Context]
    [DecidableEq Context] [Fintype Target] [Nonempty Target] [Fintype Nullifier]
    [Nonempty Nullifier] :
    ProbComp (RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr) := do
  let com ← ProbComp.uniform (Key → ComDigest)
  let tag ← ProbComp.uniform (ComDigest × Salt × Context → Target)
  let deriveFin ← ProbComp.uniform (Key × Context × Fin maxCtr → Nullifier)
  return ⟨com, tag, deriveFin⟩

/-- Direct external oracle queries to `(Com, Tag, Derive)` made by a ROM Definition 3 adversary. -/
inductive RomDef3ExtQuery (Key ComDigest Salt Context : Type) where
  /-- Query `Com(key)`. -/
  | com (key : Key)
  /-- Query `Tag(c, salt, ctxIss)`. -/
  | tag (c : ComDigest) (salt : Salt) (ctxIss : Context)
  /-- Query `Derive(key, ctxRed, ctr)`. -/
  | derive (key : Key) (ctxRed : Context) (ctr : ℕ)

/-- Oracle response specification for `RomDef3ExtQuery`. -/
abbrev romDef3ExtReply (Key ComDigest Salt Context Target Nullifier : Type) :
    RomDef3ExtQuery Key ComDigest Salt Context → Type
  | .com _ => ComDigest
  | .tag _ _ _ => Target
  | .derive _ _ _ => Nullifier

end ExternalOracleModel

/-! ### ROM Definition 3 adversary interface and real-world experiment -/

section Def3Model

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut : Type}

/-- Combined oracle queries of a ROM Definition 3 anonymity adversary: internal `Π_VitH` oracle
`H` (left), external `(Com, Tag, Derive)` oracles (right-left), and `Def3Query` (right-right). -/
abbrev RomDef3Query (PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ : Type) :=
  HQ ⊕ (RomDef3ExtQuery Key ComDigest Salt Context ⊕
    Def3Query (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof))

/-- Response specification for `RomDef3Query`. -/
abbrev romDef3Reply (PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
    HQ HOut : Type) :
    RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ → Type :=
  (fun _ : HQ => HOut) ⊕ₒ
    (romDef3ExtReply Key ComDigest Salt Context Target Nullifier ⊕ₒ
      def3Reply (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof))

/-- Adaptive ROM Definition 3 adversary against VOLE-IHAT outputting a guess bit `b'`. -/
abbrev RomDef3Adversary (PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
    Proof HQ HOut : Type) :=
  ProbOracleComp
    (romDef3Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ
      HOut)
    Bool

/-- Cost indicator charging `1` per internal `H` query made by a `RomDef3Adversary`. -/
def romDef3HCost :
    RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost indicator charging `1` per direct `Com` query made by a `RomDef3Adversary`. -/
def romDef3ComCost :
    RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ → ℕ
  | .inr (.inl (.com _)) => 1
  | _ => 0

/-- Cost indicator charging `1` per direct `Derive` query made by a `RomDef3Adversary`. -/
def romDef3DeriveCost :
    RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ → ℕ
  | .inr (.inl (.derive _ _ _)) => 1
  | _ => 0

/-- Cost indicator charging `1` per regular `Def3Query.redeem` call made by a
`RomDef3Adversary`. -/
def romDef3RedeemCost :
    RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ → ℕ
  | .inr (.inr (.redeem _ _ _ _ _ _)) => 1
  | _ => 0

/-- Shared show-bound validity check (`1 ≤ B` and within optional `maxShowsCap`). -/
def def3ValidBound (maxShowsCap : Option ℕ) (B : ℕ) : Bool :=
  decide (1 ≤ B) && match maxShowsCap with
    | none => true
    | some cap => decide (B ≤ cap)

/-- Shared Definition 3 challenge-admissibility predicate. -/
def def3ChallengeAdmissible {T : MultiShowTypes} [DecidableEq T.PK] [DecidableEq T.Context]
    (validPK : T.PK → Bool) (maxAnchorsCap maxShowsCap : Option ℕ)
    (pk0 pk1 : T.PK) (redeemed : List (ClientId × T.Context × ℕ))
    (c : Def3Challenge T) : Bool :=
  validPolicyList validPK maxAnchorsCap c.policy && def3ValidBound maxShowsCap c.bound &&
    decide (c.ctr0 < c.bound) && decide (c.ctr1 < c.bound) &&
    decide (pk0 ∈ c.policy) && decide (pk1 ∈ c.policy) &&
    decide ((false, c.ctxRed, c.ctr0) ∉ redeemed) &&
    decide ((true, c.ctxRed, c.ctr1) ∉ redeemed)

section RealModel

variable [DecidableEq PK] [DecidableEq Target] [DecidableEq HQ] [Fintype HOut] [Nonempty HOut]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut)

/-- Real-world redemption step running `(p.vith O).prove` against the shared lazy `H` cache. -/
noncomputable def romDef3RedeemReal
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (e : VoleMoleEndorsement Key Salt Preimage) (P : List PK) (ctxIss ctxRed : Context)
    (chal : Challenge) (B ctr : ℕ) (hCache : List (HQ × HOut)) :
    ProbComp (Option (Nullifier × Proof) × List (HQ × HOut)) :=
  if validPolicyList p.validPK p.maxAnchorsCap P && def3ValidBound p.maxShowsCap B &&
      decide (ctr < B) then
    let c := O.com e.key
    let t := O.tag (c, e.salt, ctxIss)
    match Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk e.preimage = t)) P with
    | none => pure (none, hCache)
    | some i =>
      let nf := O.derive (e.key, ctxRed, ctr)
      let x : RedeemInstance PK Context Challenge Nullifier := ⟨P, nf, ctxIss, ctxRed, chal, B⟩
      let w : RedeemWitness Key Preimage ComDigest Salt := ⟨e.key, ctr, e.preimage, c, e.salt, i⟩
      do
        let (pf?, hCache') ←
          (((p.vith O).prove x w).runState (memoize fun _ => ProbComp.uniform HOut)).run hCache
        return (pf?.map (nf, ·), hCache')
  else pure (none, hCache)

/-- Real-world ROM Definition 3 oracle handler for VOLE-IHAT with pre-sampled keys `(key₀, key₁)`,
external oracles `O`, challenge bit `b`, and lazy internal `Π_VitH` random oracle `H`. -/
noncomputable def romDef3RealHandler [DecidableEq Context]
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (b : Bool) (key₀ key₁ : Key)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ) :
    StateT
      (Def3State (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
        × List (HQ × HOut))
      ProbComp
      (romDef3Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ
        HOut q) := fun (st, hCache) =>
  match q with
  | .inl hq => do
    let (y, hCache') ← memoize (fun _ => ProbComp.uniform HOut) hq hCache
    return (y, (st, hCache'))
  | .inr (.inl (.com k)) => pure (O.com k, (st, hCache))
  | .inr (.inl (.tag c salt ctx)) => pure (O.tag (c, salt, ctx), (st, hCache))
  | .inr (.inl (.derive k ctx ctr)) => pure (O.derive (k, ctx, ctr), (st, hCache))
  | .inr (.inr (.setCtxIss ctx)) =>
    match st.ctxIss with
    | some _ => pure (false, (st, hCache))
    | none => pure (true, ({ st with ctxIss := some ctx }, hCache))
  | .inr (.inr (.request h pk)) =>
    match st.ctxIss, (st.client h).requested with
    | some ctx, none =>
      if !p.validPK pk then pure (none, (st, hCache))
      else
        let key := if h then key₁ else key₀
        let c := O.com key
        let cs' := { st.client h with requested := some (pk, ⟨pk, ctx, key, c⟩) }
        pure (some c, (st.setClient h cs', hCache))
    | _, _ => pure (none, (st, hCache))
  | .inr (.inr (.finalize h resp)) =>
    match (st.client h).requested, (st.client h).finalized with
    | some (_, cst), none =>
      let e? :=
        if decide (p.sys.eval cst.pk resp.2 = O.tag (cst.com, resp.1, cst.ctxIss)) then
          some ⟨cst.key, resp.1, resp.2⟩
        else none
      let cs' := { st.client h with finalized := some e? }
      pure (true, (st.setClient h cs', hCache))
    | _, _ => pure (false, (st, hCache))
  | .inr (.inr (.redeem h P ctxRed chal B ctr)) =>
    match st.ctxIss, (st.client h).finalized with
    | some ctxIss, some (some e) =>
      if !(def3ValidBound p.maxShowsCap B && decide (ctr < B)) ||
          st.conflictsWithChallenge h ctxRed ctr then
        pure (none, (st, hCache))
      else do
        let (pf?, hCache') ← romDef3RedeemReal p O e P ctxIss ctxRed chal B ctr hCache
        return (pf?, ({ st with redeemed := (h, ctxRed, ctr) :: st.redeemed }, hCache'))
    | _, _ => pure (none, (st, hCache))
  | .inr (.inr (.challenge c)) =>
    match st.ctxIss, st.challenged, st.c0.requested, st.c1.requested,
        st.c0.finalized, st.c1.finalized with
    | some ctxIss, none, some (pk0, _), some (pk1, _), some end0?, some end1? =>
      if !def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap pk0 pk1 st.redeemed c then
        pure (none, (st, hCache))
      else
        let st' := { st with challenged := some (c.ctxRed, c.ctr0, c.ctr1) }
        match end0?, end1? with
        | some e0, some e1 => do
          let eFirst := if b then e1 else e0
          let ctrFirst := if b then c.ctr1 else c.ctr0
          let eSecond := if b then e0 else e1
          let ctrSecond := if b then c.ctr0 else c.ctr1
          let (pfFirst, hCache₁) ←
            romDef3RedeemReal p O eFirst c.policy ctxIss c.ctxRed c.chal c.bound ctrFirst hCache
          let (pfSecond, hCache₂) ←
            romDef3RedeemReal p O eSecond c.policy ctxIss c.ctxRed c.chal c.bound ctrSecond hCache₁
          return (some (pfFirst, pfSecond), (st', hCache₂))
        | _, _ => pure (none, (st', hCache))
    | _, _, _, _, _, _ => pure (none, (st, hCache))

/-- Fixed-bit ROM Definition 3 anonymity world for VOLE-IHAT ([Katz2026MOLE], Section 3.2,
Game `G_0`). -/
noncomputable def romDef3WorldGame [DecidableEq Context]
    [Fintype Key] [DecidableEq Key] [Nonempty Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier] (maxCtr : ℕ)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (b : Bool) : Experiment := do
  let tbl ← sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr
  let key₀ ← ProbComp.uniform Key
  let key₁ ← ProbComp.uniform Key
  Prod.fst <$>
    ((A.runState (romDef3RealHandler p tbl.toVoleOracles b key₀ key₁)).run (Def3State.init, []))

end RealModel

/-! ### Translation into `VoleVitH.PVSpec` (Definition 6 bridge) -/

section PVBridge

variable [DecidableEq PK]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut)
  (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
  (prefixOfKey : Key → Prefix)

/-- VOLE-IHAT redemption step querying `VoleVitH.PVSpec`'s proving channel `.inl` on
`(x, (prefixOfKey e.key, w))`. -/
def romDef3RedeemViaProve [DecidableEq Target]
    (e : VoleMoleEndorsement Key Salt Preimage) (P : List PK) (ctxIss ctxRed : Context)
    (chal : Challenge) (B ctr : ℕ) :
    ProbOracleComp
      (VoleVitH.PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
        (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut))
      (Option (Nullifier × Proof)) :=
  if validPolicyList p.validPK p.maxAnchorsCap P && def3ValidBound p.maxShowsCap B &&
      decide (ctr < B) then
    let c := O.com e.key
    let t := O.tag (c, e.salt, ctxIss)
    match Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk e.preimage = t)) P with
    | none => pure none
    | some i =>
      let nf := O.derive (e.key, ctxRed, ctr)
      let x : RedeemInstance PK Context Challenge Nullifier := ⟨P, nf, ctxIss, ctxRed, chal, B⟩
      let w : RedeemWitness Key Preimage ComDigest Salt := ⟨e.key, ctr, e.preimage, c, e.salt, i⟩
      Option.map (nf, ·) <$> ProbOracleComp.query (Sum.inl (x, (prefixOfKey e.key, w)))
  else pure none

/-- Stateful `Def3` + external-RO challenger handler executing inside `VoleVitH.PVSpec`
(forwarding `H` queries to `.inr` and routing redemption proofs to `.inl`). -/
def romDef3ChallengerHandler [DecidableEq Context] [DecidableEq Target]
    (b : Bool) (key₀ key₁ : Key)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ) :
    StateT
      (Def3State (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
        Nullifier Proof))
      (ProbOracleComp
        (VoleVitH.PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
          (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut)))
      (romDef3Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ
        HOut q) := fun st =>
  match q with
  | .inl hq => (·, st) <$> ProbOracleComp.query (Sum.inr hq)
  | .inr (.inl (.com k)) => pure (O.com k, st)
  | .inr (.inl (.tag c salt ctx)) => pure (O.tag (c, salt, ctx), st)
  | .inr (.inl (.derive k ctx ctr)) => pure (O.derive (k, ctx, ctr), st)
  | .inr (.inr (.setCtxIss ctx)) =>
    match st.ctxIss with
    | some _ => pure (false, st)
    | none => pure (true, { st with ctxIss := some ctx })
  | .inr (.inr (.request h pk)) =>
    match st.ctxIss, (st.client h).requested with
    | some ctx, none =>
      if !p.validPK pk then pure (none, st)
      else
        let key := if h then key₁ else key₀
        let c := O.com key
        let cs' := { st.client h with requested := some (pk, ⟨pk, ctx, key, c⟩) }
        pure (some c, st.setClient h cs')
    | _, _ => pure (none, st)
  | .inr (.inr (.finalize h resp)) =>
    match (st.client h).requested, (st.client h).finalized with
    | some (_, cst), none =>
      let e? :=
        if decide (p.sys.eval cst.pk resp.2 = O.tag (cst.com, resp.1, cst.ctxIss)) then
          some ⟨cst.key, resp.1, resp.2⟩
        else none
      let cs' := { st.client h with finalized := some e? }
      pure (true, st.setClient h cs')
    | _, _ => pure (false, st)
  | .inr (.inr (.redeem h P ctxRed chal B ctr)) =>
    match st.ctxIss, (st.client h).finalized with
    | some ctxIss, some (some e) =>
      if !(def3ValidBound p.maxShowsCap B && decide (ctr < B)) ||
          st.conflictsWithChallenge h ctxRed ctr then
        pure (none, st)
      else do
        let pf? ← romDef3RedeemViaProve p O prefixOfKey e P ctxIss ctxRed chal B ctr
        return (pf?, { st with redeemed := (h, ctxRed, ctr) :: st.redeemed })
    | _, _ => pure (none, st)
  | .inr (.inr (.challenge c)) =>
    match st.ctxIss, st.challenged, st.c0.requested, st.c1.requested,
        st.c0.finalized, st.c1.finalized with
    | some ctxIss, none, some (pk0, _), some (pk1, _), some end0?, some end1? =>
      if !def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap pk0 pk1 st.redeemed c then
        pure (none, st)
      else
        let st' := { st with challenged := some (c.ctxRed, c.ctr0, c.ctr1) }
        match end0?, end1? with
        | some e0, some e1 => do
          let eFirst := if b then e1 else e0
          let ctrFirst := if b then c.ctr1 else c.ctr0
          let eSecond := if b then e0 else e1
          let ctrSecond := if b then c.ctr0 else c.ctr1
          let pfFirst ←
            romDef3RedeemViaProve p O prefixOfKey eFirst c.policy ctxIss c.ctxRed c.chal c.bound
              ctrFirst
          let pfSecond ←
            romDef3RedeemViaProve p O prefixOfKey eSecond c.policy ctxIss c.ctxRed c.chal c.bound
              ctrSecond
          return (some (pfFirst, pfSecond), st')
        | _, _ => pure (none, st')
    | _, _, _, _, _, _ => pure (none, st)

/-- Compile a `RomDef3Adversary` together with the Definition 3 challenger into a single
`VoleVitH.PVSpec` distinguisher program for Definition 6. -/
def romDef3ToPV [DecidableEq Context] [DecidableEq Target]
    (b : Bool) (key₀ key₁ : Key)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    ProbOracleComp
      (VoleVitH.PVSpec (RedeemInstance PK Context Challenge Nullifier) Prefix
        (RedeemWitness Key Preimage ComDigest Salt) Proof HQ (fun _ => HOut))
      Bool :=
  Prod.fst <$>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (romDef3ChallengerHandler p O prefixOfKey b key₀ key₁))
      A).run Def3State.init

private lemma isCostBounded_redeemViaProve_prove [DecidableEq Target]
    (e : VoleMoleEndorsement Key Salt Preimage) (P : List PK)
    (ctxIss ctxRed : Context) (chal : Challenge) (B ctr : ℕ) :
    IsCostBounded (Sum.elim (fun _ => 0) VoleVitH.pvProveCost)
      (romDef3RedeemViaProve p O prefixOfKey e P ctxIss ctxRed chal B ctr) 1 := by
  unfold romDef3RedeemViaProve
  split_ifs
  · dsimp only
    cases Cslib.ForMathlib.List.findLastMatchIdx? _ P with
    | none => exact .pure _ 1
    | some i =>
      exact (isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query VoleVitH.pvProveCost _)
  · exact .pure _ 1

private lemma isCostBounded_redeemViaProve_ro [DecidableEq Target]
    (e : VoleMoleEndorsement Key Salt Preimage) (P : List PK)
    (ctxIss ctxRed : Context) (chal : Challenge) (B ctr : ℕ) :
    IsCostBounded (Sum.elim (fun _ => 0) VoleVitH.pvROCost)
      (romDef3RedeemViaProve p O prefixOfKey e P ctxIss ctxRed chal B ctr) 0 := by
  unfold romDef3RedeemViaProve
  split_ifs
  · dsimp only
    cases Cslib.ForMathlib.List.findLastMatchIdx? _ P with
    | none => exact .pure _ 0
    | some i =>
      exact (isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query VoleVitH.pvROCost _)
  · exact .pure _ 0

private def challengeProveBudget {T : MultiShowTypes} (st : Def3State T) : ℕ :=
  match st.challenged with
  | none => 2
  | some _ => 0

/-- Any ROM Definition 3 adversary making at most `qRedeem` regular `redeem` calls induces at most
`qRedeem + 2` `OProve` queries in `romDef3ToPV` (the `+ 2` covers the single admissible challenge
pair regardless of repeated `challenge` queries). -/
theorem isCostBounded_romDef3ToPV_prove [DecidableEq Context] [DecidableEq Target]
    (b : Bool) (key₀ key₁ : Key)
    {A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut} {qRedeem : ℕ}
    (hRedeem : IsCostBounded (Sum.elim (fun _ => 0) romDef3RedeemCost) A qRedeem) :
    IsCostBounded (Sum.elim (fun _ => 0) VoleVitH.pvProveCost)
      (romDef3ToPV p O prefixOfKey b key₀ key₁ A) (qRedeem + 2) := by
  have hgen : ∀ (prog : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge
        Nullifier Proof HQ HOut) {n : ℕ},
      IsCostBounded (Sum.elim (fun _ => 0) romDef3RedeemCost) prog n →
      ∀ st, IsCostBounded (Sum.elim (fun _ => 0) VoleVitH.pvProveCost)
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (romDef3ChallengerHandler p O prefixOfKey b key₀ key₁))
          prog).run st) (n + challengeProveBudget st) := by
    intro prog n hprog
    induction hprog with
    | pure a n =>
      intro st
      exact IsCostBounded.pure (a, st) _
    | liftBind op cont n _ ih =>
      intro st
      rcases op with m | q
      · simp only [Sum.elim_inl] at ih ⊢
        change IsCostBounded _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x => _) _
        exact ProbOracleComp.isCostBounded_sample_bind fun x => ih x st
      · simp only [Sum.elim_inr] at ih ⊢
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind]
        dsimp only [StateT.run] at ih ⊢
        have hchSet : ∀ (h : Bool) cs,
            challengeProveBudget (st.setClient h cs) = challengeProveBudget st :=
          fun h _ => by cases h <;> rfl
        rcases q with hq | eq | (ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c) <;>
          simp only [romDef3ChallengerHandler, romDef3RedeemCost, Nat.add_zero]
        · simp only [map_eq_pure_bind, bind_assoc, pure_bind]
          exact (ProbOracleComp.isCostBounded_query VoleVitH.pvProveCost
            (Sum.inr hq)).bind_zero_left fun y => ih y st
        · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
            simpa only [romDef3ChallengerHandler, romDef3RedeemCost, Nat.add_zero, pure_bind] using
              ih _ st
        · cases st.ctxIss <;> simpa only [pure_bind, challengeProveBudget] using ih _ _
        · split
          · split_ifs
            · simpa only [pure_bind] using ih _ _
            all_goals
              simp only [pure_bind]
              rw [← hchSet]
              exact ih _ _
          · simpa only [pure_bind] using ih _ _
        · split
          · simp only [pure_bind]
            rw [← hchSet]
            exact ih _ _
          · simpa only [pure_bind] using ih _ _
        · split
          · rename_i ctxIss e _ _
            split_ifs
            · simpa only [pure_bind] using (ih _ st).mono (by omega)
            · simp only [bind_assoc, pure_bind]
              refine ((isCostBounded_redeemViaProve_prove p O prefixOfKey e P ctxIss ctxRed chal B
                ctr).bind fun pf? => ih pf? _).mono ?_
              simp [challengeProveBudget]
              omega
          · simpa only [pure_bind] using (ih _ st).mono (by omega)
        · split
          · rename_i ctxIss pk0 _ pk1 _ end0? end1? _ hch _ _ _ _
            split_ifs
            · simpa only [pure_bind] using ih _ st
            all_goals
              split
              · simp only [bind_assoc, pure_bind]
                refine ((isCostBounded_redeemViaProve_prove p O prefixOfKey _ c.policy ctxIss
                    c.ctxRed c.chal c.bound _).bind fun pf1 =>
                  (isCostBounded_redeemViaProve_prove p O prefixOfKey _ c.policy ctxIss c.ctxRed
                    c.chal c.bound _).bind fun pf2 => ih (some (pf1, pf2)) _).mono ?_
                simp [challengeProveBudget, hch]
                omega
              · simpa only [pure_bind] using
                  (ih _ _).mono (by simp [challengeProveBudget, hch])
          · simpa only [pure_bind] using ih _ st
  exact (isCostBounded_map_iff Prod.fst _ _).mpr (hgen A hRedeem Def3State.init)

/-- `romDef3ToPV` preserves the adversary's internal `H`-query budget `qH'`. -/
theorem isCostBounded_romDef3ToPV_ro [DecidableEq Context] [DecidableEq Target]
    (b : Bool) (key₀ key₁ : Key)
    {A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut} {qH' : ℕ}
    (hH : IsCostBounded (Sum.elim (fun _ => 0) romDef3HCost) A qH') :
    IsCostBounded (Sum.elim (fun _ => 0) VoleVitH.pvROCost)
      (romDef3ToPV p O prefixOfKey b key₀ key₁ A) qH' := by
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun q st => ?_) hH Def3State.init
  change IsCostBounded _ (romDef3ChallengerHandler p O prefixOfKey b key₀ key₁ q st) _
  rcases q with hq | eq | (ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c) <;>
    simp only [romDef3ChallengerHandler, romDef3HCost]
  · exact (isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query VoleVitH.pvROCost (Sum.inr hq))
  · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;> exact .pure _ 0
  · cases st.ctxIss <;> exact .pure _ 0
  · split
    · split_ifs <;> exact .pure _ 0
    · exact .pure _ 0
  · split <;> exact .pure _ 0
  · split
    · rename_i ctxIss e _ _
      split_ifs
      · exact .pure _ 0
      · exact (isCostBounded_redeemViaProve_ro p O prefixOfKey e P ctxIss ctxRed chal B
          ctr).bind_pure
    · exact .pure _ 0
  · split
    · rename_i ctxIss _ _ _ _ _ _ _ _ _ _ _ _
      split_ifs
      · exact .pure _ 0
      all_goals
        split
        · exact (isCostBounded_redeemViaProve_ro p O prefixOfKey _ c.policy ctxIss c.ctxRed
            c.chal c.bound _).bind_zero_left fun _ =>
            (isCostBounded_redeemViaProve_ro p O prefixOfKey _ c.policy ctxIss c.ctxRed
              c.chal c.bound _).bind_pure
        · exact .pure _ 0
    · exact .pure _ 0

private lemma redeemViaProve_realPV_eq [DecidableEq Target]
    [DecidableEq HQ] [Fintype HOut] [Nonempty HOut]
    (R : RedeemInstance PK Context Challenge Nullifier →
      Prefix × RedeemWitness Key Preimage ComDigest Salt → Bool)
    (hR : ∀ x w, R x w = true ↔ (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key)
    (e : VoleMoleEndorsement Key Salt Preimage) (P : List PK) (ctxIss ctxRed : Context)
    (chal : Challenge) (B ctr : ℕ) (hCache : List (HQ × HOut)) :
    ProbOracleComp.runWith
      (VoleVitH.realPVHandler R
        (fun x w hc =>
          ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
            ((p.vith O).prove x w.2) hc)
        (memoize fun _ => PMF.uniformOfFintype HOut))
      (romDef3RedeemViaProve p O prefixOfKey e P ctxIss ctxRed chal B ctr) hCache =
    ProbComp.eval (romDef3RedeemReal p O e P ctxIss ctxRed chal B ctr hCache) := by
  unfold romDef3RedeemViaProve romDef3RedeemReal
  by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P &&
      def3ValidBound p.maxShowsCap B && decide (ctr < B)) = true
  · simp only [hcond, ↓reduceIte]
    cases hfind : Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk e.preimage = O.tag (O.com e.key, e.salt, ctxIss))) P with
    | none => simp [runWith_norm]
    | some i =>
      simp only [Bool.and_eq_true, def3ValidBound, decide_eq_true_eq] at hcond
      obtain ⟨⟨hP, hB1, hBcap⟩, hctr⟩ := hcond
      obtain ⟨hi_lt, hi_match, _⟩ := Cslib.ForMathlib.List.findLastMatchIdx?_eq_some_iff.mp hfind
      have hrel : (p.vith O).rel
          ⟨P, O.derive (e.key, ctxRed, ctr), ctxIss, ctxRed, chal, B⟩
          ⟨e.key, ctr, e.preimage, O.com e.key, e.salt, i⟩ :=
        (p.vith_rel O _ _).mpr
          ⟨hP, ⟨hB1, fun cap hcap => by simpa [hcap] using hBcap⟩, hi_lt, hctr, rfl,
            (of_decide_eq_true hi_match).symm, rfl⟩
      have hRtrue : R
          ⟨P, O.derive (e.key, ctxRed, ctr), ctxIss, ctxRed, chal, B⟩
          (prefixOfKey e.key, ⟨e.key, ctr, e.preimage, O.com e.key, e.salt, i⟩) = true :=
        (hR _ _).mpr ⟨hrel, rfl⟩
      simp only [runWith_norm, VoleVitH.realPVHandler, hRtrue, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState, ProbComp.eval_memoize,
        ProbComp.eval_uniform, ← PMF.bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  · simp [hcond, runWith_norm]

end PVBridge

/-- Exact distributional equivalence between `romDef3WorldGame` and averaging `VoleVitH.realPVGame`
over uniform `(tbl, key₀, key₁)` for any Boolean relation `R` matching
`(p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key`. -/
theorem eval_romDef3WorldGame_eq_bind_realPVGame [DecidableEq PK] [DecidableEq Context]
    [DecidableEq Target] [DecidableEq HQ] [Fintype HOut] [Nonempty HOut]
    [Fintype Key] [DecidableEq Key] [Nonempty Key]
    [Fintype ComDigest] [DecidableEq ComDigest] [Nonempty ComDigest]
    [Fintype Salt] [DecidableEq Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut) (maxCtr : ℕ) (prefixOfKey : Key → Prefix)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (b : Bool)
    (R : VoleOracles Key ComDigest Salt Context Target Nullifier →
      RedeemInstance PK Context Challenge Nullifier →
      Prefix × RedeemWitness Key Preimage ComDigest Salt → Bool)
    (hR : ∀ O x w, R O x w = true ↔ (p.vith O).rel x w.2 ∧ w.1 = prefixOfKey w.2.key) :
    ProbComp.eval (romDef3WorldGame p maxCtr A b) =
      (ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr)).bind
        fun tbl =>
          (PMF.uniformOfFintype Key).bind fun key₀ =>
            (PMF.uniformOfFintype Key).bind fun key₁ =>
              VoleVitH.realPVGame
                (R tbl.toVoleOracles)
                (fun x w hc =>
                  ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
                    ((p.vith tbl.toVoleOracles).prove x w.2) hc)
                (memoize fun _ => PMF.uniformOfFintype HOut) []
                (romDef3ToPV p tbl.toVoleOracles prefixOfKey b key₀ key₁ A) := by
  simp only [romDef3WorldGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_map,
    ProbOracleComp.eval_runState]
  refine congrArg _ (funext fun tbl => congrArg _ (funext fun key₀ => congrArg _ (funext fun key₁ =>
    ?_)))
  let O := tbl.toVoleOracles
  let realH := VoleVitH.realPVHandler (R O)
    (fun x w hc =>
      ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype HOut)
        ((p.vith O).prove x w.2) hc)
    (memoize fun _ => PMF.uniformOfFintype HOut)
  have hfuse := congrArg (PMF.map fun x => x.1.1)
    (ProbOracleComp.runWith_run_interpret
      (romDef3ChallengerHandler p O prefixOfKey b key₀ key₁) realH A Def3State.init [])
  have hstep :
      (fun q sh =>
        (ProbOracleComp.runWith realH
          ((romDef3ChallengerHandler p O prefixOfKey b key₀ key₁ q).run sh.1) sh.2).map
            fun ((r, st'), hc') => (r, (st', hc'))) =
      (fun q sh => ProbComp.eval (romDef3RealHandler p O b key₀ key₁ q sh)) := by
    funext q ⟨st, hc⟩
    rcases q with hq | eq | (ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c) <;>
      simp only [romDef3ChallengerHandler, romDef3RealHandler, StateT.run]
    · simp [realH, VoleVitH.realPVHandler, runWith_norm, pmf_norm]
    · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;> simp [runWith_norm, pmf_norm]
    · cases st.ctxIss <;> simp [runWith_norm, pmf_norm]
    · split
      · split_ifs <;> simp [runWith_norm, pmf_norm]
      · simp [runWith_norm, pmf_norm]
    · split <;> simp [runWith_norm, pmf_norm]
    · split
      · split_ifs
        · simp [runWith_norm, pmf_norm]
        · simp only [runWith_norm, pmf_norm, realH,
            redeemViaProve_realPV_eq p O prefixOfKey (R O) (hR O)]
      · simp [runWith_norm, pmf_norm]
    · split
      · split_ifs
        · simp [runWith_norm, pmf_norm]
        all_goals
          split
          · simp [runWith_norm, pmf_norm, realH,
              redeemViaProve_realPV_eq p O prefixOfKey (R O) (hR O)]
          · simp [runWith_norm, pmf_norm]
      · simp [runWith_norm, pmf_norm]
  rw [hstep] at hfuse
  simpa only [VoleVitH.realPVGame, romDef3ToPV, O, realH, ProbOracleComp.runWith_map, PMF.map_comp,
    Function.comp_def, Prod.map] using hfuse.symm

end Def3Model

/-! ### Concrete Distinguishing-Satisfiability Witness -/

section GameCheatingWitnesses

/-- Concrete distinguishing-satisfiability witness for `romDef3WorldGame`: on a leaky
`VoleIhatParams` whose prover directly reveals `w.anchorIdx == 1`, an adversary querying `Tag`
once and issuing client `0` on `pk₀ = false` and client `1` on `pk₁ = true` achieves
distinguishing advantage `1`. -/
private example :
    let p : VoleIhatParams Bool Unit Bool Bool Unit Unit Unit Unit Unit Unit Bool Unit Unit :=
      { sys :=
          ⟨pure (false, ()), fun pk s => xor pk s, fun _ _ => pure (some false),
            fun _ => pure false⟩
        validPK := fun _ => true
        keyGen_validPK := fun _ _ => rfl
        maxShowsCap := some 2
        maxAnchorsCap := none
        vith := fun O =>
          { rel := RedeemRel (fun _ => true) (some 2) none (fun pk s => xor pk s) O
            prove := fun _ w => pure (some (w.anchorIdx == 1))
            verify := fun _ _ => pure true }
        vith_rel := fun _ _ _ => Iff.rfl }
    let A : ProbOracleComp
        (romDef3Reply Bool Unit Bool Bool Unit Unit Unit Unit Unit Unit Bool Unit Unit) Bool := do
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.setCtxIss ())))
      let t ← ProbOracleComp.query (Sum.inr (Sum.inl (RomDef3ExtQuery.tag () () ())))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.request false false)))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.finalize false ((), t))))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.request true true)))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Def3Query.finalize true ((), !t))))
      let some (some (_, pfFirst), _) ← ProbOracleComp.query
          (Sum.inr (Sum.inr (Def3Query.challenge ⟨0, 0, [false, true], (), (), 1⟩))) | return false
      return pfFirst
    Experiment.advantage (romDef3WorldGame p 2 A false) (romDef3WorldGame p 2 A true) = 1 := by
  intro p A
  let Tbl := RomDef3OracleTables Unit Unit Unit Unit Bool Unit 2
  have hadm : def3ChallengeAdmissible
      (T := voleIhatTypes Bool Unit Bool Unit Unit Unit Unit Unit Unit Bool)
      p.validPK p.maxAnchorsCap p.maxShowsCap false true []
      ⟨0, 0, [false, true], (), (), 1⟩ = true := by decide
  have hcom (tbl : Tbl) : tbl.toVoleOracles.com () = () := rfl
  have htag (tbl : Tbl) : tbl.toVoleOracles.tag ((), (), ()) = tbl.tag ((), (), ()) := rfl
  have hred (tbl : Tbl) (s : Bool) :
      ProbComp.eval
          (romDef3RedeemReal p tbl.toVoleOracles ⟨(), (), s⟩ [false, true] () () () 1 0 []) =
        PMF.pure (some ((), xor s (tbl.tag ((), (), ()))), []) := by
    have hcond : (validPolicyList p.validPK p.maxAnchorsCap [false, true] &&
        def3ValidBound p.maxShowsCap 1 && decide (0 < 1)) = true := by decide
    have hfind : Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk s = tbl.tag ((), (), ()))) [false, true] =
        some (if xor s (tbl.tag ((), (), ())) then 1 else 0) := by
      cases tbl.tag ((), (), ()) <;> cases s <;> decide
    simp only [romDef3RedeemReal, hcond, ↓reduceIte, hcom, htag, hfind]
    simp only [p, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState,
      runWith_norm, pmf_norm]
    cases tbl.tag ((), (), ()) <;> cases s <;> rfl
  have hworld (b : Bool) : ProbComp.eval (romDef3WorldGame p 2 A b) = PMF.pure b := by
    have hrun (tbl : Tbl) : ∀ k₀ k₁ : Unit, (ProbOracleComp.runWith (fun q s =>
        ProbComp.eval (romDef3RealHandler p tbl.toVoleOracles b k₀ k₁ q s))
        A (Def3State.init, [])).map Prod.fst = PMF.pure b := fun () () => by
      have hvalid : ∀ pk, p.validPK pk = true := fun _ => rfl
      have heval : ∀ pk s, p.sys.eval pk s = xor pk s := fun _ _ => rfl
      cases b <;>
        simp only [A, runWith_norm, pmf_norm, romDef3RealHandler, Def3State.init, Def3State.client,
          Def3State.setClient, Def3ClientState.init, hcom, htag, hvalid, heval,
          ProbComp.eval_bind, ProbComp.eval_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hadm, hred, Bool.false_xor, Bool.true_xor, Bool.not_not, decide_true] <;>
        cases tbl.tag ((), (), ()) <;> rfl
    simp [romDef3WorldGame, ProbComp.eval_bind, ProbComp.eval_map, ProbOracleComp.eval_runState,
      hrun, pmf_norm]
  apply NNReal.coe_injective
  rw [Experiment.advantage, Game.coe_advantage, hworld false, hworld true]
  simp [Game.succProbability]

end GameCheatingWitnesses

end Cslib.Crypto.AnonymousToken.VoleIHAT
