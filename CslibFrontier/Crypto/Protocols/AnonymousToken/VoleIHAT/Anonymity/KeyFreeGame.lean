/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Anonymity.Model
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Key-Free Simulated Anonymity Game (`G_2`) for VOLE-IHAT

Defines Game `G_2` of the VOLE-IHAT malicious-anchor anonymity reduction ([Katz2026MOLE],
Section 3.2): client commitments `cHon : Bool → ComDigest` and client nullifiers
`nfHon : Bool × Context × Fin maxCtr → Nullifier` are sampled independently of `(key₀, key₁)`,
and `Π_VitH` proofs and `H`-queries are answered by a witness-free `VoleVitH.PrefixSim`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.G2ClientState`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.G2State`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.G2State.WellFormed`: key-free challenger state for `G_2`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.g2RedeemStep`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.g2Handler`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.g2Run`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.g2Game`: Game `G_2` handler, joint execution, and output
  bit distribution.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.g2Handler_wellFormed`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.g2Handler_queriedKeys_mono`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.g2Run_support_bounds`: structural invariant, key-log
  monotonicity, and query-length bounds (`guesses.length ≤ qH'` and
  `queriedKeys.length ≤ qCom + qDerive`).
* `Cslib.Crypto.AnonymousToken.VoleIHAT.g2Game_false_eq_true`: exact symmetry
  `g2Game ... false = g2Game ... true` via lazy completion of `nfHon`
  (`RandomOracle.answer_complete` and `ProbOracleComp.runWith_map_state_of_invariant`).

## Scope and model boundaries

* Internal game-hopping infrastructure for
  `CslibFrontier/Crypto/Protocols/AnonymousToken/VoleIHAT/Anonymity.lean`; proves symmetry for any
  `maxShowsCap = some maxCtr` and any witness-free `VoleVitH.PrefixSim`.

## References

* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE], Section 3.2 (Game `G_2`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp

section KeyFreeGame

variable {PK SK Target Preimage Key Prefix ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut SimState : Type}

/-- Key-free client state for Game `G_2` (stores `ClientId` implicitly rather than `Key`). -/
structure G2ClientState (PK Salt Preimage : Type) where
  /-- Recorded issuance public key `pk_h` once `Request_h` succeeds. -/
  requested : Option PK
  /-- Recorded finalized `(salt, s)` endorsement once `Finalize_h` runs. -/
  finalized : Option (Option (Salt × Preimage))

/-- Complete state of Game `G_2` (independent of `(key₀, key₁)`). -/
structure G2State (SimState PK Context Salt Preimage Key Prefix : Type) where
  /-- Internal simulator state `st_Sim`. -/
  simState : SimState
  /-- Prefix guesses `(i, wHat)` logged by `Sim.simH`. -/
  guesses : List (ℕ × Prefix)
  /-- Chronological client owners of valid proving calls (for `PrefixHit` accounting). -/
  provedOwners : List ClientId
  /-- Keys queried directly to external `Com` or `Derive` oracles. -/
  queriedKeys : List Key
  /-- Fixed issuance context `ctx_iss`. -/
  ctxIss : Option Context
  /-- Client `0` (`false`) key-free state. -/
  c0 : G2ClientState PK Salt Preimage
  /-- Client `1` (`true`) key-free state. -/
  c1 : G2ClientState PK Salt Preimage
  /-- Redeemed `(h, ctxRed, ctr)` triples. -/
  redeemed : List (ClientId × Context × ℕ)
  /-- Recorded challenge `(ctxRed, ctr0, ctr1)` once challenged. -/
  challenged : Option (Context × ℕ × ℕ)

/-- Initial empty Game `G_2` state. -/
def G2State.init (s0 : SimState) :
    G2State SimState PK Context Salt Preimage Key Prefix :=
  ⟨s0, [], [], [], none, ⟨none, none⟩, ⟨none, none⟩, [], none⟩

/-- Select client `h`'s key-free state. -/
def G2State.client (st : G2State SimState PK Context Salt Preimage Key Prefix) (h : ClientId) :
    G2ClientState PK Salt Preimage :=
  if h then st.c1 else st.c0

/-- Update client `h`'s key-free state. -/
def G2State.setClient (st : G2State SimState PK Context Salt Preimage Key Prefix) (h : ClientId)
    (cs : G2ClientState PK Salt Preimage) :
    G2State SimState PK Context Salt Preimage Key Prefix :=
  if h then { st with c1 := cs } else { st with c0 := cs }

/-- Whether a `Redeem_h` query on `(ctxRed, ctr)` conflicts with the recorded challenge. -/
def G2State.conflictsWithChallenge [DecidableEq Context]
    (st : G2State SimState PK Context Salt Preimage Key Prefix)
    (h : ClientId) (ctxRed : Context) (ctr : ℕ) : Bool :=
  match st.challenged with
  | none => false
  | some (chCtx, ctr0, ctr1) => decide (ctxRed = chCtx ∧ ctr = if h then ctr1 else ctr0)

/-- Structural invariant on `G2State`: `requested` and `finalized` are populated only after
`ctxIss` is set. -/
def G2State.WellFormed (st : G2State SimState PK Context Salt Preimage Key Prefix) : Prop :=
  (st.ctxIss = none → st.c0.requested = none ∧ st.c1.requested = none) ∧
    (st.c0.requested = none → st.c0.finalized = none) ∧
    (st.c1.requested = none → st.c1.finalized = none)

private lemma G2State.client_setClient_self
    (st : G2State SimState PK Context Salt Preimage Key Prefix) (h : ClientId)
    (cs : G2ClientState PK Salt Preimage) :
    (st.setClient h cs).client h = cs := by
  cases h <;> rfl

private lemma G2State.client_setClient_ne
    (st : G2State SimState PK Context Salt Preimage Key Prefix) {h h' : ClientId} (hne : h' ≠ h)
    (cs : G2ClientState PK Salt Preimage) :
    (st.setClient h cs).client h' = st.client h' := by
  cases h <;> cases h' <;> simp_all [G2State.client, G2State.setClient]

private lemma G2State.setClient_wellFormed
    {st : G2State SimState PK Context Salt Preimage Key Prefix} {ctxIss : Context} {pk : PK}
    {h : ClientId} {cs : G2ClientState PK Salt Preimage}
    (hctx : st.ctxIss = some ctxIss) (hreq : cs.requested = some pk) (hwf : st.WellFormed) :
    (st.setClient h cs).WellFormed := by
  cases h
  · exact ⟨fun hn => by simp [G2State.setClient, hctx] at hn,
      fun hn => by simp [G2State.setClient, hreq] at hn, hwf.2.2⟩
  · exact ⟨fun hn => by simp [G2State.setClient, hctx] at hn,
      hwf.2.1, fun hn => by simp [G2State.setClient, hreq] at hn⟩

private lemma G2State.setClient_fields
    (st : G2State SimState PK Context Salt Preimage Key Prefix) (h : ClientId)
    (cs : G2ClientState PK Salt Preimage) :
    (st.setClient h cs).guesses = st.guesses ∧
      (st.setClient h cs).queriedKeys = st.queriedKeys ∧
      (st.setClient h cs).ctxIss = st.ctxIss ∧
      (st.setClient h cs).redeemed = st.redeemed ∧
      (st.setClient h cs).challenged = st.challenged := by
  cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

section G2Core

variable [DecidableEq PK]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut) (maxCtr : ℕ)
  (Sim : VoleVitH.PrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ
    (fun _ => HOut) SimState)

/-- Single simulated redemption inside Game `G_2` using independent honest commitments `cHon` and
nullifiers `nfHon`. -/
noncomputable def g2RedeemStep [DecidableEq Target] [Inhabited Nullifier]
    (tag : ComDigest × Salt × Context → Target)
    (cHon : Bool → ComDigest) (nfHon : Bool × Context × Fin maxCtr → Nullifier)
    (h : Bool) (salt : Salt) (s : Preimage) (P : List PK) (ctxIss ctxRed : Context)
    (chal : Challenge) (B ctr : ℕ) (simSt : SimState) (owners : List ClientId) :
    PMF (Option (Nullifier × Proof) × SimState × List ClientId) :=
  if validPolicyList p.validPK p.maxAnchorsCap P && def3ValidBound p.maxShowsCap B &&
      decide (ctr < B) then
    let c := cHon h
    let t := tag (c, salt, ctxIss)
    match Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk s = t)) P with
    | none => PMF.pure (none, simSt, owners)
    | some _ =>
      let nf := if hlt : ctr < maxCtr then nfHon (h, ctxRed, ⟨ctr, hlt⟩) else default
      let x : RedeemInstance PK Context Challenge Nullifier := ⟨P, nf, ctxIss, ctxRed, chal, B⟩
      (Sim.simP x simSt).map fun (pf?, simSt') => (pf?.map (nf, ·), simSt', owners ++ [h])
  else PMF.pure (none, simSt, owners)

/-- Game `G_2` oracle handler (completely independent of `(key₀, key₁)`). -/
noncomputable def g2Handler [DecidableEq Context] [DecidableEq Target] [Inhabited Nullifier]
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (nfHon : Bool × Context × Fin maxCtr → Nullifier) (b : Bool)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (st : G2State SimState PK Context Salt Preimage Key Prefix) :
    PMF (romDef3Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ
        HOut q ×
      G2State SimState PK Context Salt Preimage Key Prefix) :=
  match q with
  | .inl hq =>
    (Sim.simH hq st.simState).map fun ((y, guess?), s') =>
      let L' := match guess? with | none => st.guesses | some g => g :: st.guesses
      (y, { st with simState := s', guesses := L' })
  | .inr (.inl (.com k)) =>
    PMF.pure (tA.com k, { st with queriedKeys := k :: st.queriedKeys })
  | .inr (.inl (.tag c salt ctx)) =>
    PMF.pure (tA.tag (c, salt, ctx), st)
  | .inr (.inl (.derive k ctx ctr)) =>
    PMF.pure (tA.toVoleOracles.derive (k, ctx, ctr), { st with queriedKeys := k :: st.queriedKeys })
  | .inr (.inr (.setCtxIss ctx)) =>
    match st.ctxIss with
    | some _ => PMF.pure (false, st)
    | none => PMF.pure (true, { st with ctxIss := some ctx })
  | .inr (.inr (.request h pk)) =>
    match st.ctxIss, (st.client h).requested with
    | some _, none =>
      if !p.validPK pk then PMF.pure (none, st)
      else PMF.pure (some (cHon h), st.setClient h { st.client h with requested := some pk })
    | _, _ => PMF.pure (none, st)
  | .inr (.inr (.finalize h resp)) =>
    match st.ctxIss, (st.client h).requested, (st.client h).finalized with
    | some ctxIss, some pk, none =>
      let e? :=
        if decide (p.sys.eval pk resp.2 = tA.tag (cHon h, resp.1, ctxIss)) then some resp else none
      PMF.pure (true, st.setClient h { st.client h with finalized := some e? })
    | _, _, _ => PMF.pure (false, st)
  | .inr (.inr (.redeem h P ctxRed chal B ctr)) =>
    match st.ctxIss, (st.client h).finalized with
    | some ctxIss, some (some (salt, s)) =>
      if !(def3ValidBound p.maxShowsCap B && decide (ctr < B)) ||
          st.conflictsWithChallenge h ctxRed ctr then
        PMF.pure (none, st)
      else
        (g2RedeemStep p maxCtr Sim tA.tag cHon nfHon h salt s P ctxIss ctxRed chal B ctr
          st.simState st.provedOwners).map fun (pf?, simSt', owners') =>
          (pf?, { st with
            simState := simSt'
            provedOwners := owners'
            redeemed := (h, ctxRed, ctr) :: st.redeemed })
    | _, _ => PMF.pure (none, st)
  | .inr (.inr (.challenge c)) =>
    match st.ctxIss, st.challenged, st.c0.requested, st.c1.requested,
        st.c0.finalized, st.c1.finalized with
    | some ctxIss, none, some pk0, some pk1, some end0?, some end1? =>
      if !def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap pk0 pk1 st.redeemed c then
        PMF.pure (none, st)
      else
        let st' := { st with challenged := some (c.ctxRed, c.ctr0, c.ctr1) }
        match end0?, end1? with
        | some (salt0, s0), some (salt1, s1) =>
          let (saltFirst, sFirst, ctrFirst) :=
            if b then (salt1, s1, c.ctr1) else (salt0, s0, c.ctr0)
          let (saltSecond, sSecond, ctrSecond) :=
            if b then (salt0, s0, c.ctr0) else (salt1, s1, c.ctr1)
          (g2RedeemStep p maxCtr Sim tA.tag cHon nfHon b saltFirst sFirst c.policy ctxIss
            c.ctxRed c.chal c.bound ctrFirst st'.simState st'.provedOwners).bind
              fun (pfFirst, simSt₁, owners₁) =>
            (g2RedeemStep p maxCtr Sim tA.tag cHon nfHon (!b) saltSecond sSecond c.policy ctxIss
              c.ctxRed c.chal c.bound ctrSecond simSt₁ owners₁).map
                fun (pfSecond, simSt₂, owners₂) =>
                  (some (pfFirst, pfSecond),
                    { st' with simState := simSt₂, provedOwners := owners₂ })
        | _, _ => PMF.pure (none, st')
    | _, _, _, _, _, _ => PMF.pure (none, st)

/-- Game `G_2` joint output-and-state distribution (independent of `(key₀, key₁)`). -/
noncomputable def g2Run [DecidableEq Context] [DecidableEq Target]
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
    [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (b : Bool) :
    PMF (Bool × G2State SimState PK Context Salt Preimage Key Prefix) := do
  let tA ← ProbComp.eval (sampleRomDef3Oracles Key ComDigest Salt Context Target Nullifier maxCtr)
  let cHon ← PMF.uniformOfFintype (Bool → ComDigest)
  let nfHon ← PMF.uniformOfFintype (Bool × Context × Fin maxCtr → Nullifier)
  ProbOracleComp.runWith (g2Handler p maxCtr Sim tA cHon nfHon b) A (G2State.init Sim.init)

/-- Game `G_2` output-bit distribution. -/
-- negative-witness: exempt (internal key-free game G_2, bit-independent via g2Game_false_eq_true)
noncomputable def g2Game [DecidableEq Context] [DecidableEq Target]
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
    [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (b : Bool) : Game :=
  (g2Run p maxCtr Sim A b).map Prod.fst

/-! ### Structural invariants and query-length bounds on `G_2` -/

private lemma g2Handler_def3_step [DecidableEq Context] [DecidableEq Target] [Inhabited Nullifier]
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (nfHon : Bool × Context × Fin maxCtr → Nullifier) (b : Bool)
    (dq : Def3Query (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof))
    (st : G2State SimState PK Context Salt Preimage Key Prefix)
    {r st'}
    (hmem : (r, st') ∈ (g2Handler p maxCtr Sim tA cHon nfHon b (.inr (.inr dq)) st).support) :
    st'.guesses = st.guesses ∧ st'.queriedKeys = st.queriedKeys ∧
      (st.WellFormed → st'.WellFormed) := by
  rcases dq with ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c <;>
    simp only [g2Handler] at hmem
  · cases hctx : st.ctxIss <;> simp only [hctx] at hmem
    · supp_cases hmem
      exact ⟨rfl, rfl, fun hwf => ⟨fun hn => by simp at hn, hwf.2.1, hwf.2.2⟩⟩
    · supp_cases hmem
      exact ⟨rfl, rfl, id⟩
  · split at hmem
    · supp_cases hmem
      · exact ⟨rfl, rfl, id⟩
      · have hf := G2State.setClient_fields st h { st.client h with requested := some pk }
        exact ⟨hf.1, hf.2.1, G2State.setClient_wellFormed ‹_› rfl⟩
    · supp_cases hmem
      exact ⟨rfl, rfl, id⟩
  · split at hmem
    · supp_cases hmem
      exact ⟨by cases h <;> rfl, by cases h <;> rfl,
        G2State.setClient_wellFormed ‹st.ctxIss = some _› ‹(st.client h).requested = some _›⟩
    · supp_cases hmem
      exact ⟨rfl, rfl, id⟩
  · split at hmem
    · supp_cases hmem
      · exact ⟨rfl, rfl, id⟩
      · exact ⟨rfl, rfl, fun hwf => ⟨fun hn => by simp [‹st.ctxIss = some _›] at hn,
          hwf.2.1, hwf.2.2⟩⟩
    · supp_cases hmem
      exact ⟨rfl, rfl, id⟩
  · split at hmem
    · rename_i ctxIss pk0 pk1 end0? end1? hctx _ _ _ _ _
      by_cases hadm : (!def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap
          pk0 pk1 st.redeemed c) = true
      · simp only [hadm, ↓reduceIte] at hmem
        supp_cases hmem
        exact ⟨rfl, rfl, id⟩
      · simp only [hadm, Bool.false_eq_true, ↓reduceIte] at hmem
        split at hmem <;> supp_cases hmem <;>
          exact ⟨rfl, rfl, fun hwf => ⟨fun hn => by simp [hctx] at hn,
            hwf.2.1, hwf.2.2⟩⟩
    · supp_cases hmem
      exact ⟨rfl, rfl, id⟩

/-- `g2Handler` preserves `G2State.WellFormed` on every supported transition. -/
theorem g2Handler_wellFormed [DecidableEq Context] [DecidableEq Target] [Inhabited Nullifier]
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (nfHon : Bool × Context × Fin maxCtr → Nullifier) (b : Bool)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (st : G2State SimState PK Context Salt Preimage Key Prefix) (hwf : st.WellFormed)
    {r st'} (hmem : (r, st') ∈ (g2Handler p maxCtr Sim tA cHon nfHon b q st).support) :
    st'.WellFormed := by
  rcases q with hq | (eq | dq)
  · simp only [g2Handler] at hmem
    supp_cases hmem
    exact hwf
  · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
    · simp only [g2Handler] at hmem
      supp_cases hmem
      exact hwf
  · exact (g2Handler_def3_step p maxCtr Sim tA cHon nfHon b dq st hmem).2.2 hwf

/-- `g2Handler` monotonically preserves `queriedKeys`. -/
theorem g2Handler_queriedKeys_mono [DecidableEq Context] [DecidableEq Target]
    [Inhabited Nullifier]
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (nfHon : Bool × Context × Fin maxCtr → Nullifier) (b : Bool)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (st : G2State SimState PK Context Salt Preimage Key Prefix)
    {r st'} (hmem : (r, st') ∈ (g2Handler p maxCtr Sim tA cHon nfHon b q st).support)
    {k : Key} (hk : k ∈ st.queriedKeys) :
    k ∈ st'.queriedKeys := by
  rcases q with hq | (eq | dq)
  · simp only [g2Handler] at hmem
    supp_cases hmem
    exact hk
  · rcases eq with k' | ⟨c, salt, ctx⟩ | ⟨k', ctx, ctr⟩ <;>
    · simp only [g2Handler] at hmem
      supp_cases hmem
      simp [hk]
  · rw [(g2Handler_def3_step p maxCtr Sim tA cHon nfHon b dq st hmem).2.1]
    exact hk

/-- Structural length bounds on any supported final state of `g2Run`:
`guesses.length ≤ qH'` and `queriedKeys.length ≤ qCom + qDerive`. -/
theorem g2Run_support_bounds [DecidableEq Context] [DecidableEq Target]
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
    [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) (b : Bool) {qH' qCom qDerive : ℕ}
    (hH : IsCostBounded (Sum.elim (fun _ => 0) romDef3HCost) A qH')
    (hCom : IsCostBounded (Sum.elim (fun _ => 0) romDef3ComCost) A qCom)
    (hDerive : IsCostBounded (Sum.elim (fun _ => 0) romDef3DeriveCost) A qDerive)
    {out : Bool} {st : G2State SimState PK Context Salt Preimage Key Prefix}
    (hmem : (out, st) ∈ (g2Run p maxCtr Sim A b).support) :
    st.guesses.length ≤ qH' ∧ st.queriedKeys.length ≤ qCom + qDerive := by
  simp only [g2Run, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨tA, -, cHon, -, nfHon, -, hrun⟩
  have hG := ProbOracleComp.IsCostBounded.measure_runWith_le hH
    (g2Handler p maxCtr Sim tA cHon nfHon b) (fun s => s.guesses.length)
    (fun q s res s' hs => by
      rcases q with hq | (eq | dq)
      · simp only [g2Handler, PMF.mem_support_map_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨⟨⟨_, g?⟩, _⟩, -, -, rfl⟩
        cases g? <;> simp [romDef3HCost]
      · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
        · simp only [g2Handler] at hs
          supp_cases hs
          simp [romDef3HCost]
      · rw [(g2Handler_def3_step p maxCtr Sim tA cHon nfHon b dq s hs).1]
        simp [romDef3HCost]) hrun
  have hCD : IsCostBounded (Sum.elim (fun _ => 0) fun q => romDef3ComCost q + romDef3DeriveCost q)
      A (qCom + qDerive) :=
    (hCom.add hDerive).of_le fun x => by cases x <;> simp
  have hK := ProbOracleComp.IsCostBounded.measure_runWith_le hCD
    (g2Handler p maxCtr Sim tA cHon nfHon b) (fun s => s.queriedKeys.length)
    (fun q s res s' hs => by
      rcases q with hq | (eq | dq)
      · simp only [g2Handler] at hs
        supp_cases hs
        simp [romDef3ComCost, romDef3DeriveCost]
      · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
        · simp only [g2Handler] at hs
          supp_cases hs
          simp [romDef3ComCost, romDef3DeriveCost]
      · rw [(g2Handler_def3_step p maxCtr Sim tA cHon nfHon b dq s hs).2.1]
        simp [romDef3ComCost, romDef3DeriveCost]) hrun
  simp only [G2State.init, List.length_nil, Nat.zero_add] at hG hK
  exact ⟨hG, hK⟩

end G2Core

/-! ### Exact `G_2(false) = G_2(true)` symmetry via lazy `nfHon` completion -/

private abbrev NfCache (Context Nullifier : Type) (maxCtr : ℕ) :=
  RandomOracle.Cache (fun _ : Bool × Context × Fin maxCtr => Nullifier)

/-- Predicate identifying the two challenge nullifier slots in `NfCache`. -/
private def g2IsChallengeKey [DecidableEq Context] {maxCtr : ℕ}
    (ch : Option (Context × ℕ × ℕ)) (k : Bool × Context × Fin maxCtr) : Bool :=
  match ch with
  | none => false
  | some (chCtx, ctr0, ctr1) => decide (k.2.1 = chCtx ∧ k.2.2.val = if k.1 then ctr1 else ctr0)

/-- Erase `provedOwners` and both challenge-slot entries from the lazy cache. -/
private def g2CleanCache [DecidableEq Context] {maxCtr : ℕ}
    (sc : G2State SimState PK Context Salt Preimage Key Prefix ×
      NfCache Context Nullifier maxCtr) :
    G2State SimState PK Context Salt Preimage Key Prefix × NfCache Context Nullifier maxCtr :=
  ({ sc.1 with provedOwners := [] },
    fun k => if g2IsChallengeKey sc.1.challenged k then none else sc.2 k)

private def G2AnswerInv [DecidableEq PK] [DecidableEq Context]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut) (maxCtr : ℕ)
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest)
    (sc : G2State SimState PK Context Salt Preimage Key Prefix ×
      NfCache Context Nullifier maxCtr) : Prop :=
  (∀ k v, sc.2 k = some v → g2IsChallengeKey sc.1.challenged k = false →
    (k.1, k.2.1, k.2.2.val) ∈ sc.1.redeemed) ∧
  (∀ h ctxIss pk salt s, sc.1.ctxIss = some ctxIss →
    (sc.1.client h).requested = some pk →
    (sc.1.client h).finalized = some (some (salt, s)) →
    p.sys.eval pk s = tA.tag (cHon h, salt, ctxIss)) ∧
  sc.1.WellFormed

section LazySymmetry

variable [DecidableEq PK] [DecidableEq Context] [DecidableEq Target]
  [Fintype Nullifier] [Nonempty Nullifier] [Inhabited Nullifier]
  (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
    Nullifier Proof HQ HOut) (maxCtr : ℕ)
  (Sim : VoleVitH.PrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ
    (fun _ => HOut) SimState)

private noncomputable def g2RedeemAnswer
    (tag : ComDigest × Salt × Context → Target) (cHon : Bool → ComDigest)
    (h : Bool) (salt : Salt) (s : Preimage) (P : List PK) (ctxIss ctxRed : Context)
    (chal : Challenge) (B ctr : ℕ) (simSt : SimState) (owners : List ClientId)
    (cache : NfCache Context Nullifier maxCtr) :
    PMF (Option (Nullifier × Proof) × SimState × List ClientId ×
      NfCache Context Nullifier maxCtr) :=
  if validPolicyList p.validPK p.maxAnchorsCap P && def3ValidBound p.maxShowsCap B &&
      decide (ctr < B) then
    let c := cHon h
    let t := tag (c, salt, ctxIss)
    match Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk s = t)) P with
    | none => PMF.pure (none, simSt, owners, cache)
    | some _ =>
      let nfStep : PMF (Nullifier × NfCache Context Nullifier maxCtr) :=
        if hlt : ctr < maxCtr then
          RandomOracle.answer (fun _ => PMF.uniformOfFintype Nullifier)
            (h, ctxRed, ⟨ctr, hlt⟩) cache
        else PMF.pure (default, cache)
      nfStep.bind fun (nf, cache') =>
        let x : RedeemInstance PK Context Challenge Nullifier := ⟨P, nf, ctxIss, ctxRed, chal, B⟩
        (Sim.simP x simSt).map fun (pf?, simSt') =>
          (pf?.map (nf, ·), simSt', owners ++ [h], cache')
  else PMF.pure (none, simSt, owners, cache)

private noncomputable def g2AnswerHandler
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (b : Bool)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (sc : G2State SimState PK Context Salt Preimage Key Prefix ×
      NfCache Context Nullifier maxCtr) :
    PMF (romDef3Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ
        HOut q ×
      (G2State SimState PK Context Salt Preimage Key Prefix ×
        NfCache Context Nullifier maxCtr)) :=
  let (st, cache) := sc
  match q with
  | .inr (.inr (.redeem h P ctxRed chal B ctr)) =>
    match st.ctxIss, (st.client h).finalized with
    | some ctxIss, some (some (salt, s)) =>
      if !(def3ValidBound p.maxShowsCap B && decide (ctr < B)) ||
          st.conflictsWithChallenge h ctxRed ctr then
        PMF.pure (none, (st, cache))
      else
        (g2RedeemAnswer p maxCtr Sim tA.tag cHon h salt s P ctxIss ctxRed chal B ctr
          st.simState st.provedOwners cache).map fun (pf?, simSt', owners', cache') =>
          (pf?, ({ st with
            simState := simSt'
            provedOwners := owners'
            redeemed := (h, ctxRed, ctr) :: st.redeemed }, cache'))
    | _, _ => PMF.pure (none, (st, cache))
  | .inr (.inr (.challenge c)) =>
    match st.ctxIss, st.challenged, st.c0.requested, st.c1.requested,
        st.c0.finalized, st.c1.finalized with
    | some ctxIss, none, some pk0, some pk1, some end0?, some end1? =>
      if !def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap pk0 pk1 st.redeemed c then
        PMF.pure (none, (st, cache))
      else
        let st' := { st with challenged := some (c.ctxRed, c.ctr0, c.ctr1) }
        match end0?, end1? with
        | some (salt0, s0), some (salt1, s1) =>
          let (saltFirst, sFirst, ctrFirst) :=
            if b then (salt1, s1, c.ctr1) else (salt0, s0, c.ctr0)
          let (saltSecond, sSecond, ctrSecond) :=
            if b then (salt0, s0, c.ctr0) else (salt1, s1, c.ctr1)
          (g2RedeemAnswer p maxCtr Sim tA.tag cHon b saltFirst sFirst c.policy ctxIss
            c.ctxRed c.chal c.bound ctrFirst st'.simState st'.provedOwners cache).bind
              fun (pfFirst, simSt₁, owners₁, cache₁) =>
            (g2RedeemAnswer p maxCtr Sim tA.tag cHon (!b) saltSecond sSecond c.policy ctxIss
              c.ctxRed c.chal c.bound ctrSecond simSt₁ owners₁ cache₁).map
                fun (pfSecond, simSt₂, owners₂, cache₂) =>
                  (some (pfFirst, pfSecond),
                    ({ st' with simState := simSt₂, provedOwners := owners₂ }, cache₂))
        | _, _ => PMF.pure (none, (st', cache))
    | _, _, _, _, _, _ => PMF.pure (none, (st, cache))
  | q =>
    (g2Handler p maxCtr Sim tA cHon (fun _ => default) b q st).map fun (r, st') => (r, (st', cache))

private lemma g2RedeemAnswer_complete [Fintype Context]
    (tag : ComDigest × Salt × Context → Target) (cHon : Bool → ComDigest)
    (h : Bool) (salt : Salt) (s : Preimage) (P : List PK) (ctxIss ctxRed : Context)
    (chal : Challenge) (B ctr : ℕ) (simSt : SimState) (owners : List ClientId)
    (cache : NfCache Context Nullifier maxCtr) :
    (g2RedeemAnswer p maxCtr Sim tag cHon h salt s P ctxIss ctxRed chal B ctr simSt owners
        cache).bind (fun (pf?, simSt', owners', cache') =>
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype Nullifier) cache').map
        fun nfHon => (pf?, simSt', owners', nfHon)) =
    (RandomOracle.complete (fun _ => PMF.uniformOfFintype Nullifier) cache).bind fun nfHon =>
      (g2RedeemStep p maxCtr Sim tag cHon nfHon h salt s P ctxIss ctxRed chal B ctr simSt
        owners).map fun (pf?, simSt', owners') => (pf?, simSt', owners', nfHon) := by
  unfold g2RedeemAnswer g2RedeemStep
  by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P &&
      def3ValidBound p.maxShowsCap B && decide (ctr < B)) = true
  · simp only [hcond, ↓reduceIte]
    cases Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk s = tag (cHon h, salt, ctxIss))) P with
    | none => simp [PMF.map, pmf_norm]
    | some _ =>
      by_cases hlt : ctr < maxCtr
      · simp only [hlt, ↓reduceDIte, pmf_norm]
        have hcomp := RandomOracle.answer_complete
          (fun _ : Bool × Context × Fin maxCtr => PMF.uniformOfFintype Nullifier)
          cache (h, ctxRed, ⟨ctr, hlt⟩)
        simp only [PMF.monad_bind_eq_bind] at hcomp
        calc
          _ = ((RandomOracle.answer (fun _ => PMF.uniformOfFintype Nullifier)
                (h, ctxRed, ⟨ctr, hlt⟩) cache).bind fun (nf, cache') =>
                (RandomOracle.complete (fun _ => PMF.uniformOfFintype Nullifier) cache').map
                  (nf, ·)).bind fun (nf, nfHon) =>
                (Sim.simP ⟨P, nf, ctxIss, ctxRed, chal, B⟩ simSt).map
                  fun (pf?, simSt') => (pf?.map (nf, ·), simSt', owners ++ [h], nfHon) := by
            pmf_swap
          _ = _ := by
            rw [hcomp]
            simp only [pmf_norm]
      · simp only [hlt, ↓reduceDIte, pmf_norm]
        pmf_swap
  · simp [hcond, PMF.map, pmf_norm]

private lemma g2Game_eq_answer [Fintype Context]
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (b : Bool)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    ((PMF.uniformOfFintype (Bool × Context × Fin maxCtr → Nullifier)).bind fun nfHon =>
        (ProbOracleComp.runWith (g2Handler p maxCtr Sim tA cHon nfHon b) A
          (G2State.init Sim.init)).map Prod.fst) =
      (ProbOracleComp.runWith (g2AnswerHandler p maxCtr Sim tA cHon b) A
        (G2State.init Sim.init, fun _ => none)).map Prod.fst := by
  let comp : NfCache Context Nullifier maxCtr → PMF (Bool × Context × Fin maxCtr → Nullifier) :=
    RandomOracle.complete fun _ => PMF.uniformOfFintype Nullifier
  let relate (sc : G2State SimState PK Context Salt Preimage Key Prefix ×
      NfCache Context Nullifier maxCtr) := (comp sc.2).map (sc.1, ·)
  let eagerHandler
      (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
      (sn : G2State SimState PK Context Salt Preimage Key Prefix ×
        (Bool × Context × Fin maxCtr → Nullifier)) :=
    (g2Handler p maxCtr Sim tA cHon sn.2 b q sn.1).map fun (r, st') => (r, (st', sn.2))
  have hRedMap {α : Type} (f : Option (Nullifier × Proof) × SimState × List ClientId ×
      (Bool × Context × Fin maxCtr → Nullifier) → α)
      h salt s P ctxIss ctxRed chal B ctr simSt owners cache :=
    by
      simpa only [comp, pmf_norm] using
        congrArg (PMF.map f) (g2RedeemAnswer_complete p maxCtr Sim tA.tag cHon h salt s P ctxIss
          ctxRed chal B ctr simSt owners cache)
  have hIndep {q} {st : G2State SimState PK Context Salt Preimage Key Prefix} {cache}
      (hnf : ∀ nfHon, g2Handler p maxCtr Sim tA cHon nfHon b q st =
        g2Handler p maxCtr Sim tA cHon (fun _ => default) b q st)
      (hans : g2AnswerHandler p maxCtr Sim tA cHon b q (st, cache) =
        (g2Handler p maxCtr Sim tA cHon (fun _ => default) b q st).map
          fun (r, st') => (r, (st', cache))) :
      (g2AnswerHandler p maxCtr Sim tA cHon b q (st, cache)).bind (fun x =>
          (relate x.2).map (x.1, ·)) = (relate (st, cache)).bind (eagerHandler q) := by
    rw [hans]
    simp only [relate, eagerHandler, pmf_norm, hnf]
    pmf_swap
  have hsim := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (g2AnswerHandler p maxCtr Sim tA cHon b) eagerHandler relate (fun _ => True) (by simp)
    (fun q ⟨st, cache⟩ _ => by
      rcases q with hq | (k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩) |
        (ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c)
      all_goals try exact hIndep (fun _ => rfl) rfl
      · simp only [relate, eagerHandler, g2AnswerHandler, g2Handler, pmf_norm]
        split
        · rename_i ctxIss salt s hctx hfin
          by_cases hg : (!(def3ValidBound p.maxShowsCap B && decide (ctr < B)) ||
              st.conflictsWithChallenge h ctxRed ctr) = true
          · simp only [hctx, hfin, hg, ↓reduceIte, PMF.map, pmf_norm]
          · simp only [hctx, hfin, hg, Bool.false_eq_true, ↓reduceIte, pmf_norm]
            exact hRedMap (fun x => (x.1, ({ st with
              ctxIss := some ctxIss, simState := x.2.1, provedOwners := x.2.2.1
              redeemed := (h, ctxRed, ctr) :: st.redeemed }, x.2.2.2)))
              h salt s P ctxIss ctxRed chal B ctr st.simState st.provedOwners cache
        · simp only [PMF.map, pmf_norm]
      · simp only [relate, eagerHandler, g2AnswerHandler, g2Handler, pmf_norm]
        split
        · rename_i ctxIss pk0 pk1 end0? end1? hctx hch hr0 hr1 hf0 hf1
          by_cases hadm : (!def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap
              pk0 pk1 st.redeemed c) = true
          · simp only [hctx, hch, hr0, hr1, hf0, hf1, hadm, ↓reduceIte, PMF.map, pmf_norm]
          · simp only [hctx, hch, hr0, hr1, hf0, hf1, hadm, Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i salt0 s0 salt1 s1
              let st' := { st with
                ctxIss := some ctxIss
                challenged := some (c.ctxRed, c.ctr0, c.ctr1) }
              let sOf (h : Bool) := if h then (salt1, s1) else (salt0, s0)
              let cOf (h : Bool) := if h then c.ctr1 else c.ctr0
              have htrip : (if b then (salt1, s1, c.ctr1) else (salt0, s0, c.ctr0)) =
                  ((sOf b).1, (sOf b).2, cOf b) ∧
                  (if b then (salt0, s0, c.ctr0) else (salt1, s1, c.ctr1)) =
                  ((sOf (!b)).1, (sOf (!b)).2, cOf (!b)) := by cases b <;> exact ⟨rfl, rfl⟩
              simp only [htrip.1, htrip.2, comp, pmf_norm]
              refine Eq.trans (congrArg (PMF.bind _) (funext fun x =>
                hRedMap (fun y => (some (x.1, y.1),
                  ({ st' with simState := y.2.1, provedOwners := y.2.2.1 }, y.2.2.2)))
                  (!b) (sOf (!b)).1 (sOf (!b)).2 c.policy ctxIss c.ctxRed c.chal c.bound
                  (cOf (!b)) x.2.1 x.2.2.1 x.2.2.2)) ?_
              simpa only [comp, pmf_norm] using congrArg (PMF.bind · fun x =>
                (g2RedeemStep p maxCtr Sim tA.tag cHon x.2.2.2 (!b) (sOf (!b)).1 (sOf (!b)).2
                  c.policy ctxIss c.ctxRed c.chal c.bound (cOf (!b)) x.2.1 x.2.2.1).map fun y =>
                    (some (x.1, y.1),
                      ({ st' with simState := y.2.1, provedOwners := y.2.2 }, x.2.2.2)))
                (g2RedeemAnswer_complete p maxCtr Sim tA.tag cHon b (sOf b).1 (sOf b).2 c.policy
                  ctxIss c.ctxRed c.chal c.bound (cOf b) st'.simState st'.provedOwners cache)
            · simp only [PMF.map, pmf_norm]
        · simp only [PMF.map, pmf_norm])
    A (G2State.init Sim.init, fun _ => none) trivial
  have hread : ∀ nfHon,
      (ProbOracleComp.runWith eagerHandler A (G2State.init Sim.init, nfHon)).map Prod.fst =
        (ProbOracleComp.runWith (g2Handler p maxCtr Sim tA cHon nfHon b) A
          (G2State.init Sim.init)).map Prod.fst := fun nfHon => by
    simpa only [pmf_norm] using congrArg (PMF.map Prod.fst)
      (ProbOracleComp.runWith_map_state_of_invariant eagerHandler
        (g2Handler p maxCtr Sim tA cHon nfHon b) Prod.fst (fun sn => sn.2 = nfHon)
        (fun _ _ hsn _ _ hm => by
          simp only [eagerHandler] at hm
          supp_cases hm
          exact hsn)
        (fun q sn hsn => by
          subst hsn
          simp only [eagerHandler, PMF.map_comp, Function.comp_def]
          exact PMF.map_id _)
        A (G2State.init Sim.init, nfHon) rfl)
  simpa only [relate, comp, RandomOracle.complete_empty, PMF.pi_uniformOfFintype, pmf_norm,
    hread] using hsim.symm

/-- Bit-independent cleaned handler: identical to `g2AnswerHandler` except `provedOwners` stays
empty and admissible challenges sample two fresh uniform nullifiers without touching `cache`. -/
private noncomputable def g2CleanAnswerHandler
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (sc : G2State SimState PK Context Salt Preimage Key Prefix ×
      NfCache Context Nullifier maxCtr) :
    PMF (romDef3Reply PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ
        HOut q ×
      (G2State SimState PK Context Salt Preimage Key Prefix ×
        NfCache Context Nullifier maxCtr)) :=
  let (st, cache) := sc
  match q with
  | .inr (.inr (.redeem h P ctxRed chal B ctr)) =>
    match st.ctxIss, (st.client h).finalized with
    | some ctxIss, some (some (salt, s)) =>
      if !(def3ValidBound p.maxShowsCap B && decide (ctr < B)) ||
          st.conflictsWithChallenge h ctxRed ctr then
        PMF.pure (none, (st, cache))
      else
        (g2RedeemAnswer p maxCtr Sim tA.tag cHon h salt s P ctxIss ctxRed chal B ctr
          st.simState [] cache).map fun (pf?, simSt', _, cache') =>
          (pf?, ({ st with
            simState := simSt'
            provedOwners := []
            redeemed := (h, ctxRed, ctr) :: st.redeemed }, cache'))
    | _, _ => PMF.pure (none, (st, cache))
  | .inr (.inr (.challenge c)) =>
    match st.ctxIss, st.challenged, st.c0.requested, st.c1.requested,
        st.c0.finalized, st.c1.finalized with
    | some ctxIss, none, some pk0, some pk1, some end0?, some end1? =>
      if !def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap pk0 pk1 st.redeemed c then
        PMF.pure (none, (st, cache))
      else
        let st' := { st with challenged := some (c.ctxRed, c.ctr0, c.ctr1), provedOwners := [] }
        match end0?, end1? with
        | some _, some _ =>
          (PMF.uniformOfFintype Nullifier).bind fun nf1 =>
            (Sim.simP ⟨c.policy, nf1, ctxIss, c.ctxRed, c.chal, c.bound⟩ st'.simState).bind
              fun (pf1, simSt₁) =>
                (PMF.uniformOfFintype Nullifier).bind fun nf2 =>
                  (Sim.simP ⟨c.policy, nf2, ctxIss, c.ctxRed, c.chal, c.bound⟩ simSt₁).map
                    fun (pf2, simSt₂) =>
                      (some (pf1.map (nf1, ·), pf2.map (nf2, ·)),
                        ({ st' with simState := simSt₂ },
                          fun k => if g2IsChallengeKey st'.challenged k then none else cache k))
        | _, _ => PMF.pure (none, (st', fun k =>
            if g2IsChallengeKey st'.challenged k then none else cache k))
    | _, _, _, _, _, _ => PMF.pure (none, (st, cache))
  | q => g2AnswerHandler p maxCtr Sim tA cHon false q (st, cache)

private lemma mem_support_g2RedeemAnswer_cache
    (tag : ComDigest × Salt × Context → Target) (cHon : Bool → ComDigest)
    {h : Bool} {salt : Salt} {s : Preimage} {P : List PK} {ctxIss ctxRed : Context}
    {chal : Challenge} {B ctr : ℕ} {simSt : SimState} {owners : List ClientId}
    {cache : NfCache Context Nullifier maxCtr} {pf simSt' owners' cache'}
    (hmem : (pf, simSt', owners', cache') ∈
      (g2RedeemAnswer p maxCtr Sim tag cHon h salt s P ctxIss ctxRed chal B ctr simSt owners
        cache).support)
    {k : Bool × Context × Fin maxCtr} {v : Nullifier} (hkv : cache' k = some v) :
    (k.1 = h ∧ k.2.1 = ctxRed ∧ k.2.2.val = ctr) ∨ cache k = some v := by
  unfold g2RedeemAnswer at hmem
  by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P &&
      def3ValidBound p.maxShowsCap B && decide (ctr < B)) = true
  · simp only [hcond, ↓reduceIte] at hmem
    cases hfind : Cslib.ForMathlib.List.findLastMatchIdx?
        (fun pk => decide (p.sys.eval pk s = tag (cHon h, salt, ctxIss))) P with
    | none =>
      simp only [hfind] at hmem
      supp_cases hmem
      exact Or.inr hkv
    | some _ =>
      by_cases hlt : ctr < maxCtr
      · simp only [hfind, hlt, ↓reduceDIte] at hmem
        supp_cases hmem with ⟨⟨nf, c1⟩, hnf, _, _, _, _, _, rfl⟩
        unfold RandomOracle.answer at hnf
        cases hlk : cache (h, ctxRed, ⟨ctr, hlt⟩) with
        | none =>
          simp only [hlk] at hnf
          supp_cases hnf
          by_cases hk : k = (h, ctxRed, ⟨ctr, hlt⟩)
          · subst hk
            exact Or.inl ⟨rfl, rfl, rfl⟩
          · simp only [Function.update_of_ne hk] at hkv
            exact Or.inr hkv
        | some _ =>
          simp only [hlk] at hnf
          supp_cases hnf
          exact Or.inr hkv
      · simp only [hfind, hlt, ↓reduceDIte, PMF.pure_bind] at hmem
        supp_cases hmem
        exact Or.inr hkv
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hmem
    supp_cases hmem
    exact Or.inr hkv

private lemma g2Answer_preserves_inv
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (b : Bool)
    (q : RomDef3Query PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof HQ)
    (sc : G2State SimState PK Context Salt Preimage Key Prefix ×
      NfCache Context Nullifier maxCtr)
    (hinv : G2AnswerInv p maxCtr tA cHon sc)
    {r sc'} (hmem : (r, sc') ∈ (g2AnswerHandler p maxCtr Sim tA cHon b q sc).support) :
    G2AnswerInv p maxCtr tA cHon sc' := by
  rcases sc with ⟨st, cache⟩
  rcases hinv with ⟨hCache, hTag, hWF⟩
  dsimp only at hCache hTag hWF
  rcases q with hq | eq | (ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c)
  · simp only [g2AnswerHandler, g2Handler] at hmem
    supp_cases hmem
    exact ⟨hCache, hTag, hWF⟩
  · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
    · simp only [g2AnswerHandler, g2Handler] at hmem
      supp_cases hmem
      exact ⟨hCache, hTag, hWF⟩
  · simp only [g2AnswerHandler, g2Handler] at hmem
    cases hctx : st.ctxIss <;> simp only [hctx] at hmem <;> supp_cases hmem
    · obtain ⟨hr0, hr1⟩ := hWF.1 hctx
      refine ⟨hCache, fun h' _ _ _ _ _ _ hf => ?_, ⟨fun hn => by simp at hn, hWF.2.1, hWF.2.2⟩⟩
      cases h' <;> simp [G2State.client, hWF.2.1 hr0, hWF.2.2 hr1] at hf
    · exact ⟨hCache, hTag, hWF⟩
  · simp only [g2AnswerHandler, g2Handler] at hmem
    split at hmem
    · rename_i ctxIss hctx hreq
      supp_cases hmem
      · exact ⟨hCache, hTag, hWF⟩
      · have hfinNone : (st.client h).finalized = none := by
          cases h <;> first | exact hWF.2.1 hreq | exact hWF.2.2 hreq
        have hf := G2State.setClient_fields st h { st.client h with requested := some pk }
        refine ⟨by simpa [hf.2.2.2] using hCache, fun h' c' pk' salt' s' hc' hreq' hfin' => ?_,
          G2State.setClient_wellFormed hctx rfl hWF⟩
        by_cases hh : h' = h
        · subst hh
          simp [G2State.client_setClient_self, hfinNone] at hfin'
        · rw [G2State.client_setClient_ne st hh] at hreq' hfin'
          exact hTag h' c' pk' salt' s' (hf.2.2.1 ▸ hc') hreq' hfin'
    · supp_cases hmem
      exact ⟨hCache, hTag, hWF⟩
  · simp only [g2AnswerHandler, g2Handler] at hmem
    split at hmem
    · rename_i ctxIss pk hctx hreq hfin
      supp_cases hmem
      have hf := G2State.setClient_fields st h
        { st.client h with finalized := some (if decide (p.sys.eval pk resp.2 =
            tA.tag (cHon h, resp.1, ctxIss)) then some resp else none) }
      refine ⟨fun k v hkv hnc => hCache k v hkv (hf.2.2.2.2 ▸ hnc) |> (hf.2.2.2.1 ▸ ·),
        fun h' c' pk' salt' s' hc' hreq' hfin' => ?_,
        G2State.setClient_wellFormed hctx hreq hWF⟩
      by_cases hh : h' = h
      · subst hh
        rw [G2State.client_setClient_self] at hreq' hfin'
        obtain rfl := Option.some.inj (hctx.symm.trans (hf.2.2.1 ▸ hc'))
        obtain rfl := Option.some.inj (hreq.symm.trans hreq')
        split_ifs at hfin' with ht
        · rcases Prod.mk.inj (Option.some.inj (Option.some.inj hfin')) with ⟨rfl, rfl⟩
          exact of_decide_eq_true ht
        · simp at hfin'
      · rw [G2State.client_setClient_ne st hh] at hreq' hfin'
        exact hTag h' c' pk' salt' s' (hf.2.2.1 ▸ hc') hreq' hfin'
    · supp_cases hmem
      exact ⟨hCache, hTag, hWF⟩
  · simp only [g2AnswerHandler] at hmem
    split at hmem
    · rename_i ctxIss salt s hctx hfin
      split_ifs at hmem
      · supp_cases hmem
        exact ⟨hCache, hTag, hWF⟩
      · supp_cases hmem with ⟨⟨_, _, _, cache'⟩, hred, _, rfl⟩
        refine ⟨fun k v hkv hnc => ?_, hTag, ⟨fun hn => by simp [hctx] at hn, hWF.2.1, hWF.2.2⟩⟩
        rcases mem_support_g2RedeemAnswer_cache p maxCtr Sim tA.tag cHon hred hkv with
          ⟨rfl, rfl, hval⟩ | hprev
        · simp [hval]
        · exact List.mem_cons_of_mem _ (hCache k v hprev hnc)
    · supp_cases hmem
      exact ⟨hCache, hTag, hWF⟩
  · simp only [g2AnswerHandler] at hmem
    split at hmem
    · rename_i ctxIss pk0 pk1 o0 o1 hctx hch hr0 hr1 hf0 hf1
      by_cases hadm : (!def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap
          pk0 pk1 st.redeemed c) = true
      · simp only [hadm, ↓reduceIte] at hmem
        supp_cases hmem
        exact ⟨hCache, hTag, hWF⟩
      · simp only [hadm, Bool.false_eq_true, ↓reduceIte] at hmem
        split at hmem
        · supp_cases hmem with ⟨⟨_, _, _, c1⟩, hm1, ⟨_, _, _, c2⟩, hm2, _, rfl⟩
          refine ⟨fun k v hkv hnc => ?_, hTag, ⟨fun hn => by simp [hctx] at hn, hWF.2.1, hWF.2.2⟩⟩
          rcases mem_support_g2RedeemAnswer_cache p maxCtr Sim tA.tag cHon hm2 hkv with
            ⟨hk1, hk2, hk3⟩ | hc1
          · cases b <;> simp [g2IsChallengeKey, hk1, hk2, hk3] at hnc
          · rcases mem_support_g2RedeemAnswer_cache p maxCtr Sim tA.tag cHon hm1 hc1 with
              ⟨hk1, hk2, hk3⟩ | hc0
            · cases b <;> simp [g2IsChallengeKey, hk1, hk2, hk3] at hnc
            · exact hCache k v hc0 (by simp [hch, g2IsChallengeKey])
        · supp_cases hmem
          exact ⟨fun k v hkv _ => hCache k v hkv (by simp [hch, g2IsChallengeKey]), hTag,
            ⟨fun hn => by simp [hctx] at hn, hWF.2.1, hWF.2.2⟩⟩
    · supp_cases hmem
      exact ⟨hCache, hTag, hWF⟩

private lemma g2Answer_map_clean_challenge (hCap : p.maxShowsCap = some maxCtr)
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (b : Bool)
    (st : G2State SimState PK Context Salt Preimage Key Prefix)
    (cache : NfCache Context Nullifier maxCtr)
    (hinv : G2AnswerInv p maxCtr tA cHon (st, cache))
    (c : Def3Challenge (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof)) :
    (g2AnswerHandler p maxCtr Sim tA cHon b (.inr (.inr (.challenge c))) (st, cache)).map
        (fun x => (x.1, g2CleanCache x.2)) =
      g2CleanAnswerHandler p maxCtr Sim tA cHon (.inr (.inr (.challenge c)))
        (g2CleanCache (st, cache)) := by
  simp only [g2AnswerHandler, g2CleanAnswerHandler, g2CleanCache]
  split
  · rename_i ctxIss pk0 pk1 o0 o1 hctx hch hr0 hr1 hf0 hf1
    simp only [hctx, hch]
    by_cases hadm : (!def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap
        pk0 pk1 st.redeemed c) = true
    · simp [hctx, hch, hadm, pmf_norm]
    · simp only [hadm, Bool.false_eq_true, ↓reduceIte]
      cases o0 with
      | none => simp [g2IsChallengeKey]
      | some ss0 =>
        cases o1 with
        | none => simp [g2IsChallengeKey]
        | some ss1 =>
          have hadmT : def3ChallengeAdmissible p.validPK p.maxAnchorsCap p.maxShowsCap
              pk0 pk1 st.redeemed c = true := by simpa using hadm
          simp only [def3ChallengeAdmissible, def3ValidBound, hCap, Bool.and_eq_true,
            decide_eq_true_eq] at hadmT
          rcases hadmT with
            ⟨⟨⟨⟨⟨⟨⟨hPol, ⟨hB1, hBmax⟩⟩, hctr0⟩, hctr1⟩, hpk0⟩, hpk1⟩, hnot0⟩, hnot1⟩
          let ctrOf (h : Bool) : ℕ := if h then c.ctr1 else c.ctr0
          let ssOf (h : Bool) : Salt × Preimage := if h then ss1 else ss0
          have hltOf : ∀ h : Bool, ctrOf h < maxCtr := fun h => by
            cases h <;> exact lt_of_lt_of_le (by assumption) hBmax
          have hfindOf : ∀ h : Bool, ∃ i, Cslib.ForMathlib.List.findLastMatchIdx?
              (fun pk => decide (p.sys.eval pk (ssOf h).2 =
                tA.tag (cHon h, (ssOf h).1, ctxIss))) c.policy = some i := fun h => by
            cases h
            · exact Cslib.ForMathlib.List.exists_findLastMatchIdx?_eq_some_of_mem hpk0
                (decide_eq_true (hinv.2.1 false ctxIss pk0 ss0.1 ss0.2 hctx
                  (by simpa [G2State.client] using hr0) (by simpa [G2State.client] using hf0)))
            · exact Cslib.ForMathlib.List.exists_findLastMatchIdx?_eq_some_of_mem hpk1
                (decide_eq_true (hinv.2.1 true ctxIss pk1 ss1.1 ss1.2 hctx
                  (by simpa [G2State.client] using hr1) (by simpa [G2State.client] using hf1)))
          have hnoneOf : ∀ h : Bool, cache (h, c.ctxRed, ⟨ctrOf h, hltOf h⟩) = none := fun h => by
            cases hk : cache (h, c.ctxRed, ⟨ctrOf h, hltOf h⟩) with
            | none => rfl
            | some v =>
              have hmem := hinv.1 _ v hk (by simp [hch, g2IsChallengeKey])
              cases h <;> exact absurd hmem (by assumption)
          have hcondOf : ∀ h : Bool, (validPolicyList p.validPK p.maxAnchorsCap c.policy &&
              def3ValidBound p.maxShowsCap c.bound && decide (ctrOf h < c.bound)) = true :=
            fun h => by
              cases h <;> simp [ctrOf, def3ValidBound, hPol, hB1, hCap, hBmax, hctr0, hctr1]
          obtain ⟨i1, hfind1⟩ := hfindOf b
          obtain ⟨i2, hfind2⟩ := hfindOf (!b)
          have hne : (!b, c.ctxRed, (⟨ctrOf (!b), hltOf (!b)⟩ : Fin maxCtr)) ≠
              (b, c.ctxRed, ⟨ctrOf b, hltOf b⟩) := by
            intro h
            cases b <;> simp at h
          have htrip : (if b then (ss1.1, ss1.2, c.ctr1) else (ss0.1, ss0.2, c.ctr0)) =
              ((ssOf b).1, (ssOf b).2, ctrOf b) ∧
              (if b then (ss0.1, ss0.2, c.ctr0) else (ss1.1, ss1.2, c.ctr1)) =
              ((ssOf (!b)).1, (ssOf (!b)).2, ctrOf (!b)) := by cases b <;> exact ⟨rfl, rfl⟩
          simp only [htrip.1, htrip.2, g2RedeemAnswer, hcondOf b, hcondOf (!b), ↓reduceIte]
          rw [hfind1]
          simp only [hltOf b, ↓reduceDIte, RandomOracle.answer_of_none _ _ _ (hnoneOf b), pmf_norm]
          refine congrArg _ (funext fun nf1 => congrArg _ (funext fun ⟨pf1, simSt1⟩ => ?_))
          rw [hfind2]
          have hnone2 : Function.update cache (b, c.ctxRed, ⟨ctrOf b, hltOf b⟩) (some nf1)
              (!b, c.ctxRed, ⟨ctrOf (!b), hltOf (!b)⟩) = none := by
            rw [Function.update_of_ne hne]
            exact hnoneOf (!b)
          simp only [hltOf (!b), ↓reduceDIte, RandomOracle.answer_of_none _ _ _ hnone2, pmf_norm]
          refine congrArg _ (funext fun nf2 =>
            congrArg (PMF.map · _) (funext fun ⟨pf2, simSt2⟩ => ?_))
          congr 2
          funext k
          by_cases hk : g2IsChallengeKey (some (c.ctxRed, c.ctr0, c.ctr1)) k = true
          · simp [hk]
          · have hne1 : k ≠ (b, c.ctxRed, ⟨ctrOf b, hltOf b⟩) := fun heq => by
              subst heq
              cases b <;> simp [g2IsChallengeKey, ctrOf] at hk
            have hne2 : k ≠ (!b, c.ctxRed, ⟨ctrOf (!b), hltOf (!b)⟩) := fun heq => by
              subst heq
              cases b <;> simp [g2IsChallengeKey, ctrOf] at hk
            simp [g2IsChallengeKey, Function.update_of_ne hne2, Function.update_of_ne hne1]
  · simp [pmf_norm]

private lemma g2Answer_map_clean (hCap : p.maxShowsCap = some maxCtr)
    (tA : RomDef3OracleTables Key ComDigest Salt Context Target Nullifier maxCtr)
    (cHon : Bool → ComDigest) (b : Bool)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    (ProbOracleComp.runWith (g2AnswerHandler p maxCtr Sim tA cHon b) A
        (G2State.init Sim.init, fun _ => none)).map (fun x => (x.1, g2CleanCache x.2)) =
      ProbOracleComp.runWith (g2CleanAnswerHandler p maxCtr Sim tA cHon) A
        (G2State.init Sim.init, fun _ => none) := by
  let emptyCache : NfCache Context Nullifier maxCtr := fun _ => none
  have hinitClean : g2CleanCache (G2State.init (PK := PK) (Context := Context) (Salt := Salt)
      (Preimage := Preimage) (Key := Key) (Prefix := Prefix) Sim.init, emptyCache) =
      (G2State.init Sim.init, emptyCache) := by
    simp [g2CleanCache, G2State.init, g2IsChallengeKey]
  rw [show (G2State.init Sim.init, (fun _ => none : NfCache Context Nullifier maxCtr)) =
      g2CleanCache (G2State.init Sim.init, emptyCache) from hinitClean.symm]
  refine ProbOracleComp.runWith_map_state_of_invariant
    (g2AnswerHandler p maxCtr Sim tA cHon b) (g2CleanAnswerHandler p maxCtr Sim tA cHon)
    g2CleanCache (G2AnswerInv p maxCtr tA cHon)
    (fun q sc hinv _ _ hm => g2Answer_preserves_inv p maxCtr Sim tA cHon b q sc hinv hm)
    (fun q ⟨st, cache⟩ hinv => ?_) A (G2State.init Sim.init, emptyCache)
    ⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h _ _ => (nomatch h),
      ⟨fun _ => by simp [G2State.init], fun _ => rfl, fun _ => rfl⟩⟩
  have hcl : ∀ h, ({ st with provedOwners := [] } :
      G2State SimState PK Context Salt Preimage Key Prefix).client h = st.client h := fun h => by
    cases h <;> rfl
  rcases q with hq | (eq | dq)
  · simp [g2CleanAnswerHandler, g2AnswerHandler, g2Handler, g2CleanCache, pmf_norm]
  · rcases eq with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
      simp [g2CleanAnswerHandler, g2AnswerHandler, g2Handler, g2CleanCache]
  · rcases dq with ctx | ⟨h, pk⟩ | ⟨h, resp⟩ | ⟨h, P, ctxRed, chal, B, ctr⟩ | c
    · simp only [g2CleanAnswerHandler, g2AnswerHandler, g2Handler, g2CleanCache]
      cases hctx : st.ctxIss <;> simp [hctx]
    · simp only [g2AnswerHandler, g2CleanAnswerHandler, g2Handler, g2CleanCache, hcl]
      split
      · by_cases hpk : (!p.validPK pk) = true
        · simp [hpk]
        · cases h <;> simp [hpk, G2State.setClient, G2State.client]
      · simp
    · simp only [g2AnswerHandler, g2CleanAnswerHandler, g2Handler, g2CleanCache, hcl]
      split
      · cases h <;> simp [G2State.setClient]
      · simp
    · have hconf : ({ st with provedOwners := [] } :
          G2State SimState PK Context Salt Preimage Key Prefix).conflictsWithChallenge h ctxRed
            ctr = st.conflictsWithChallenge h ctxRed ctr := rfl
      simp only [g2CleanAnswerHandler, g2AnswerHandler, g2CleanCache, hcl, hconf]
      split
      · rename_i ctxIss salt s hctx hfin
        split_ifs with hg
        · simp [pmf_norm]
        · have hnc : st.conflictsWithChallenge h ctxRed ctr = false := by
            simp only [Bool.or_eq_true, not_or] at hg
            exact Bool.eq_false_iff.mpr hg.2
          have hlt : ctr < maxCtr := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              def3ValidBound, hCap, decide_eq_false_iff_not, not_or, not_not] at hg
            omega
          have hNotCh : g2IsChallengeKey st.challenged (h, ctxRed, ⟨ctr, hlt⟩) = false := by
            cases hch : st.challenged with
            | none => rfl
            | some ch => simpa [G2State.conflictsWithChallenge, hch, g2IsChallengeKey] using hnc
          simp only [g2RedeemAnswer]
          by_cases hcond : (validPolicyList p.validPK p.maxAnchorsCap P &&
              def3ValidBound p.maxShowsCap B && decide (ctr < B)) = true
          · simp only [hcond, ↓reduceIte]
            cases Cslib.ForMathlib.List.findLastMatchIdx? _ P with
            | none => simp [pmf_norm]
            | some _ =>
              simp only [hlt, ↓reduceDIte, RandomOracle.answer, hNotCh, Bool.false_eq_true,
                ↓reduceIte]
              cases hlk : cache (h, ctxRed, ⟨ctr, hlt⟩) with
              | some _ => simp [pmf_norm]
              | none =>
                simp only [pmf_norm]
                refine congrArg _ (funext fun nf =>
                  congrArg (PMF.map · _) (funext fun ⟨pf?, simSt'⟩ => ?_))
                congr 2
                funext k
                by_cases hk : k = (h, ctxRed, ⟨ctr, hlt⟩)
                · subst hk
                  simp [hNotCh]
                · simp [Function.update_of_ne hk]
          · simp [hcond, pmf_norm]
      · simp
    · exact g2Answer_map_clean_challenge p maxCtr Sim hCap tA cHon b st cache hinv c

end LazySymmetry

/-- Exact symmetry `g2Game ... false = g2Game ... true`: once client commitments and nullifiers
are decoupled from `(key₀, key₁)` and proofs are simulated witness-free, Game `G_2` has identical
output distribution in both worlds. -/
theorem g2Game_false_eq_true [DecidableEq PK] [DecidableEq Context] [DecidableEq Target]
    [Fintype Key] [DecidableEq Key] [Fintype ComDigest] [DecidableEq ComDigest]
    [Nonempty ComDigest] [Fintype Salt] [DecidableEq Salt] [Fintype Context]
    [Fintype Target] [Nonempty Target] [Fintype Nullifier] [Nonempty Nullifier]
    [Inhabited Nullifier]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut) (maxCtr : ℕ) (hCap : p.maxShowsCap = some maxCtr)
    (Sim : VoleVitH.PrefixSim (RedeemInstance PK Context Challenge Nullifier) Prefix Proof HQ
      (fun _ => HOut) SimState)
    (A : RomDef3Adversary PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier
      Proof HQ HOut) :
    g2Game p maxCtr Sim A false = g2Game p maxCtr Sim A true := by
  unfold g2Game g2Run
  simp only [PMF.monad_bind_eq_bind, PMF.map_bind]
  refine congrArg _ (funext fun tA => congrArg _ (funext fun cHon => ?_))
  rw [g2Game_eq_answer p maxCtr Sim tA cHon false A,
    g2Game_eq_answer p maxCtr Sim tA cHon true A]
  have hf := congrArg (PMF.map Prod.fst) (g2Answer_map_clean p maxCtr Sim hCap tA cHon false A)
  have ht := congrArg (PMF.map Prod.fst) (g2Answer_map_clean p maxCtr Sim hCap tA cHon true A)
  simp only [PMF.map_comp, Function.comp_def] at hf ht
  exact hf.trans ht.symm

end KeyFreeGame

end Cslib.Crypto.AnonymousToken.VoleIHAT
