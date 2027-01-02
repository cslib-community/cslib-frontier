/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle Partially Blind Signatures: Definitions, Correctness, and OMUF Games

This module defines a salted random-oracle partially blind (tagged blind) signature scheme over an
abstract finite additive commutative group `G` and a tag-indexed family of homomorphic trapdoor
permutations `f : PK -> Info -> (G ~+ G)`, binding public common information `info : Info`
alongside a blinded message `m : M` via a salted random oracle `H : SaltedPBSDomain Salt Info M ->
G`.

Protocol overview:
1. **Blinding (`saltedPbsBlind`):** given public key `pk`, salt `a`, common info `info`, message
   `m`, and blinding factor `r : G`, the user computes `H <a, info, m> + fwd pk info r`.
2. **Blind signing (`saltedPbsBlindSign`):** given `info` and blinded element `blinded : G` (with
   no access to `m`), the signer evaluates `(f pk info).symm blinded`.
3. **Unblinding (`saltedPbsUnblind`):** given blind signature `blindSig` and `r`, the user
   outputs `<a, info, blindSig - r>`.
4. **Public verification (`saltedPbsVerify`):** using only the forward map `fwd`, checks
   `sig.salt = a`, `sig.info = info`, and `fwd pk info sig.elem = H <a, info, m>`.

This module also defines the tag-isolated one-more unforgeability (`OMUF`) and key-only (`KOA`)
experiments and `AI-ROM` games, together with their exact random-oracle query bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPartBlindSig.SaltedPBSDomain`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.SaltedPBSSig`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.SaltedPBSChallenge`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.SaltedPBSForgeItem`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.SaltedPBSQuery`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.SaltedPBSKoaOutput`: domain records and adversary types.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsBlind`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsBlindSign`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsUnblind`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsSign`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsVerify`: blinding, signing, unblinding, and
  forward-only public verification.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsOmufExperiment`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsOmufGame`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsKoaExperiment`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsKoaGame`: tag-isolated OMUF and KOA games.

## Main results

* `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsUnblind_blindSign_blind`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsVerify_unblind_blindSign_blind`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsVerify_sign`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.saltedPbsVerify_unique`: exact correctness and uniqueness.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.isQueryBounded_saltedPbsOmufExperiment`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.isQueryBounded_saltedPbsKoaExperiment`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPartBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain Records and Scheme Operations -/

/-- Random-oracle query point binding public salt `salt`, common info tag `info`, and message
`msg`. -/
@[ext] public structure SaltedPBSDomain (Salt Info M : Type) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public common info tag agreed between signer and user. -/
  info : Info
  /-- Message being blindly signed or verified. -/
  msg : M
  deriving DecidableEq

/-- Finite enumeration of `SaltedPBSDomain Salt Info M`. -/
public instance instFintypeSaltedPBSDomain {Salt Info M : Type}
    [Fintype Salt] [Fintype Info] [Fintype M] : Fintype (SaltedPBSDomain Salt Info M) :=
  Fintype.ofEquiv (Salt × Info × M)
    { toFun := fun (a, info, m) => ⟨a, info, m⟩
      invFun := fun q => (q.salt, q.info, q.msg)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- A salted partially blind signature carrying public salt `salt`, common info tag `info`, and
unblinded group element `elem`. -/
@[ext] public structure SaltedPBSSig (Salt Info G : Type) where
  /-- Public salt bound into the signature. -/
  salt : Salt
  /-- Public common info tag bound into the signature. -/
  info : Info
  /-- Unblinded trapdoor preimage `(f pk info).symm (H <salt, info, m>)`. -/
  elem : G
  deriving DecidableEq

/-- Per-round challenge delivered to an adaptive OMUF adversary: public key `pk`, public salt
`salt`, and optional previous `(state, blindSig)` reply. -/
public structure SaltedPBSChallenge (PK Salt Info G State : Type) where
  /-- Signer public key. -/
  pk : PK
  /-- Public per-key salt. -/
  salt : Salt
  /-- Private adversary state and blind signature returned from the previous signing round. -/
  reply : Option (State × G)

/-- One `(msg, sig)` candidate pair inside a one-more forgery submission. -/
@[ext] public structure SaltedPBSForgeItem (M Salt Info G : Type) where
  /-- Candidate forged message. -/
  msg : M
  /-- Candidate partially blind signature on `msg`. -/
  sig : SaltedPBSSig Salt Info G
  deriving DecidableEq

/-- Adaptive tag-isolated OMUF adversary action: either request a blind signature on public tag
`info` and blinded element `blinded`, or submit a forgery list `items` on tag `info`. -/
public inductive SaltedPBSQuery (Info M Salt G State : Type) where
  /-- Request a blind signature on public tag `info` and blinded element `blinded`. -/
  | sign (info : Info) (blinded : G) (nextState : State)
  /-- Submit candidate forged `(msg, sig)` items on target tag `info`. -/
  | forge (info : Info) (items : List (SaltedPBSForgeItem M Salt Info G))

/-- Key-only (`q = 0`) forgery output record. -/
@[ext] public structure SaltedPBSKoaOutput (Info M Salt G : Type) where
  /-- Target public info tag. -/
  info : Info
  /-- Forged message. -/
  msg : M
  /-- Forged signature. -/
  sig : SaltedPBSSig Salt Info G
  deriving DecidableEq

/-- Online adversary callback type for adaptive tag-isolated OMUF. -/
public abbrev SaltedPBSOnline (PK Salt Info M G State : Type) : Type :=
  SaltedPBSChallenge PK Salt Info G State →
    ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G)
      (SaltedPBSQuery Info M Salt G State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive tag-isolated OMUF. -/
public abbrev SaltedPBSAdversary (PK Salt Info M G State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedPBSDomain Salt Info M) G S
    (SaltedPBSChallenge PK Salt Info G State)
    (SaltedPBSQuery Info M Salt G State)

/-- Key-only (`q = 0`) online adversary callback type. -/
public abbrev SaltedPBSKoaOnline (PK Salt Info M G : Type) : Type :=
  PK × Salt →
    ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G)
      (SaltedPBSKoaOutput Info M Salt G)

/-- Key-only (`q = 0`) `(S, T)`-`AI-ROM` adversary type. -/
public abbrev SaltedPBSKoaAdversary (PK Salt Info M G : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedPBSDomain Salt Info M) G S
    (PK × Salt) (SaltedPBSKoaOutput Info M Salt G)

/-- User blinding step: hashes `<a, info, m>` and masks with `fwd pk info r`. -/
@[expose] public def saltedPbsBlind {PK Salt Info M G : Type} [AddCommGroup G]
    (fwd : PK → Info → G → G) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) (r : G) : G :=
  H ⟨a, info, m⟩ + fwd pk info r

/-- Signer blind-signing step: applies the tag-indexed trapdoor inverse `(f pk info).symm` to the
blinded element without seeing `m`. -/
@[expose] public def saltedPbsBlindSign {PK Info G : Type} [AddCommGroup G]
    (f : PK → Info → (G ≃+ G)) (pk : PK) (info : Info) (blinded : G) : G :=
  (f pk info).symm blinded

/-- User unblinding step: removes the blinding factor `r` and attaches `(a, info)`. -/
@[expose] public def saltedPbsUnblind {Salt Info G : Type} [AddCommGroup G]
    (a : Salt) (info : Info) (blindSig r : G) : SaltedPBSSig Salt Info G :=
  ⟨a, info, blindSig - r⟩

/-- Canonical unblinded signature on `(a, info, m)` under `pk`. -/
@[expose] public def saltedPbsSign {PK Salt Info M G : Type} [AddCommGroup G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) : SaltedPBSSig Salt Info G :=
  ⟨a, info, (f pk info).symm (H ⟨a, info, m⟩)⟩

/-- Check a single signature `(salt, info, elem)` against `(a, info)` and target hash `y`. -/
@[expose] public def saltedPbsSigMatches {PK Salt Info G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) (info : Info) (y : G)
    (sig : SaltedPBSSig Salt Info G) : Bool :=
  decide (sig.salt = a ∧ sig.info = info ∧ fwd pk info sig.elem = y)

/-- Forward-only public verification: accepts `sig` on `(a, info, m)` under `pk` iff
`sig.salt = a`, `sig.info = info`, and `fwd pk info sig.elem = H <a, info, m>`. -/
@[expose] public def saltedPbsVerify {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (fwd : PK → Info → G → G) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) (sig : SaltedPBSSig Salt Info G) : Bool :=
  saltedPbsSigMatches fwd pk a info (H ⟨a, info, m⟩) sig

/-- Honest blinding, blind signing, and unblinding deterministically recover `saltedPbsSign`,
independent of the blinding factor `r`. -/
@[simp] public theorem saltedPbsUnblind_blindSign_blind {PK Salt Info M G : Type} [AddCommGroup G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) (r : G) :
    saltedPbsUnblind a info
      (saltedPbsBlindSign f pk info
        (saltedPbsBlind (fun p i x => f p i x) H pk a info m r)) r =
      saltedPbsSign f H pk a info m := by
  simp only [saltedPbsUnblind, saltedPbsBlindSign, saltedPbsBlind, saltedPbsSign, map_add,
    AddEquiv.symm_apply_apply, add_sub_cancel_right]

/-- Exact verification correctness for canonical signing. -/
@[simp] public theorem saltedPbsVerify_sign {PK Salt Info M G : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) :
    saltedPbsVerify (fun p i x => f p i x) H pk a info m (saltedPbsSign f H pk a info m) = true :=
  by simp [saltedPbsVerify, saltedPbsSigMatches, saltedPbsSign]

/-- **Exact End-to-End Verification Correctness.** Every honest blind-signing session produces a
signature accepted by public verification `saltedPbsVerify`. -/
public theorem saltedPbsVerify_unblind_blindSign_blind {PK Salt Info M G : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) (r : G) :
    saltedPbsVerify (fun p i x => f p i x) H pk a info m
      (saltedPbsUnblind a info
        (saltedPbsBlindSign f pk info
          (saltedPbsBlind (fun p i x => f p i x) H pk a info m r)) r) = true := by
  rw [saltedPbsUnblind_blindSign_blind]
  exact saltedPbsVerify_sign f H pk a info m

/-- **Signature Uniqueness.** For fixed `(pk, a, info, m)`, any verifying signature coincides with
`saltedPbsSign f H pk a info m`. -/
public theorem saltedPbsVerify_unique {PK Salt Info M G : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (H : SaltedPBSDomain Salt Info M → G)
    (pk : PK) (a : Salt) (info : Info) (m : M) {sig : SaltedPBSSig Salt Info G}
    (hver : saltedPbsVerify (fun p i x => f p i x) H pk a info m sig = true) :
    sig = saltedPbsSign f H pk a info m := by
  simp only [saltedPbsVerify, saltedPbsSigMatches, decide_eq_true_eq] at hver
  obtain ⟨hsalt, hinfo, helem⟩ := hver
  ext
  · exact hsalt
  · exact hinfo
  · exact (f pk info).injective (helem.trans ((f pk info).apply_symm_apply _).symm)

/-! ### Tag-Isolated One-More Unforgeability (`OMUF`) and `KOA` Experiments -/

/-- Query the random oracle to verify every `(msg, sig)` item in `items` on `(a, info)` under `pk`.
Makes exactly `items.length` oracle queries. -/
@[expose] public noncomputable def saltedPbsVerifyItems {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) (info : Info) :
    List (SaltedPBSForgeItem M Salt Info G) →
      ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) Bool
  | [] => pure true
  | ⟨m, sig⟩ :: rest => do
    let y ← ProbOracleComp.query ⟨a, info, m⟩
    let okRest ← saltedPbsVerifyItems fwd pk a info rest
    return saltedPbsSigMatches fwd pk a info y sig && okRest

/-- Running `saltedPbsVerifyItems` against a deterministic oracle `H` evaluates to `items.all` of
the verification predicate. -/
public theorem run_saltedPbsVerifyItems {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) (info : Info)
    (H : SaltedPBSDomain Salt Info M → G) :
    ∀ items : List (SaltedPBSForgeItem M Salt Info G),
      (saltedPbsVerifyItems fwd pk a info items).run (fun q => pure (H q)) =
        pure (items.all fun ⟨m, sig⟩ =>
          saltedPbsSigMatches fwd pk a info (H ⟨a, info, m⟩) sig)
  | [] => by simp [saltedPbsVerifyItems]
  | ⟨m, sig⟩ :: rest => by
    simp only [saltedPbsVerifyItems, run_bind, run_query, run_pure, pure_bind,
      run_saltedPbsVerifyItems fwd pk a info H rest, List.all_cons]

/-- `saltedPbsVerifyItems` makes at most `items.length` random-oracle queries. -/
public theorem isQueryBounded_saltedPbsVerifyItems {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) (info : Info) :
    ∀ items : List (SaltedPBSForgeItem M Salt Info G),
      (saltedPbsVerifyItems fwd pk a info items).IsQueryBounded items.length
  | [] => .pure true 0
  | item :: rest => by
    unfold saltedPbsVerifyItems
    refine ((IsQueryBounded.query (spec := fun _ : SaltedPBSDomain Salt Info M => G)
      ⟨a, info, item.msg⟩).bind fun _ =>
        (isQueryBounded_saltedPbsVerifyItems fwd pk a info rest).bind (m := 0)
          fun _ => .pure _ 0).mono (by simp [Nat.add_comm])

/-- Adaptive `r`-blind-signing-query tag-isolated OMUF loop under key `pk` and public salt `a`.
Blind signing on `(info, blinded)` evaluates `(f pk info).symm blinded` without querying `H` and
prepends `info` to `signedTags`. A forgery `.forge info items` wins iff `items` contains
`signedTags.count info + 1` pairwise distinct messages, all validly signed on `(a, info)`. -/
@[expose] public noncomputable def saltedPbsOmufLoop {PK Salt Info M G State : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (pk : PK) (a : Salt)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ℕ → List Info → Option (State × G) →
      ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) Bool
  | r, signedTags, st => do
    match ← B ⟨pk, a, st⟩ with
    | .forge info items =>
      if items.length = signedTags.count info + 1 ∧
          (items.map SaltedPBSForgeItem.msg).Nodup then
        saltedPbsVerifyItems (fun p i x => f p i x) pk a info items
      else
        return false
    | .sign info blinded st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        saltedPbsOmufLoop f pk a B r' (info :: signedTags)
          (some (st', (f pk info).symm blinded))

/-- Tag-isolated one-more unforgeability (`OMUF`) experiment with `q` adaptive blind-signing
queries across arbitrary tags. -/
@[expose] public noncomputable def saltedPbsOmufExperiment {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (q : ℕ)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) Bool := do
  let pk ← ProbOracleComp.sample ($ᵗ PK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedPbsOmufLoop f pk a B q [] none

/-- The `AI-ROM` tag-isolated OMUF game for salted partially blind signatures. -/
@[expose] public noncomputable def saltedPbsOmufGame {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : ℕ} (f : PK → Info → (G ≃+ G)) (q : ℕ)
    (A : SaltedPBSAdversary PK Salt Info M G State S) : Game :=
  airomGame (saltedPbsOmufExperiment f q) A

/-- Key-only attack (`KOA`, zero blind-signing queries) experiment for salted partially blind
signatures. -/
@[expose] public noncomputable def saltedPbsKoaExperiment {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    (f : PK → Info → (G ≃+ G)) (B : SaltedPBSKoaOnline PK Salt Info M G) :
    ProbOracleComp (fun _ : SaltedPBSDomain Salt Info M => G) Bool := do
  let pk ← ProbOracleComp.sample ($ᵗ PK)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let out ← B (pk, a)
  let y ← ProbOracleComp.query ⟨a, out.info, out.msg⟩
  return saltedPbsSigMatches (fun p i x => f p i x) pk a out.info y out.sig

/-- The `AI-ROM` key-only attack (`KOA`) game for salted partially blind signatures. -/
@[expose] public noncomputable def saltedPbsKoaGame {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : ℕ} (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSKoaAdversary PK Salt Info M G S) : Game :=
  airomGame (saltedPbsKoaExperiment f) A

private theorem isQueryBounded_saltedPbsOmufLoop {PK Salt Info M G State : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    {T : ℕ} (f : PK → Info → (G ≃+ G)) (pk : PK) (a : Salt)
    {B : SaltedPBSOnline PK Salt Info M G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (signedTags : List Info) (st : Option (State × G)),
      (saltedPbsOmufLoop f pk a B r signedTags st).IsQueryBounded
        ((r + 1) * T + (signedTags.length + r + 1))
  | 0, signedTags, st => by
    unfold saltedPbsOmufLoop
    refine ((hB ⟨pk, a, st⟩).bind (m := signedTags.length + 1) fun resp => ?_).mono (by omega)
    cases resp with
    | forge info items =>
      dsimp only
      split_ifs with h
      · have hle : items.length ≤ signedTags.length + 1 := by
          have hc := List.count_le_length (a := info) (l := signedTags)
          omega
        exact (isQueryBounded_saltedPbsVerifyItems (fun p i x => f p i x) pk a info items).mono hle
      · exact .pure false (signedTags.length + 1)
    | sign _ _ _ => exact .pure false (signedTags.length + 1)
  | r' + 1, signedTags, st => by
    unfold saltedPbsOmufLoop
    have heq : T + ((r' + 1) * T + (signedTags.length + 1 + r' + 1)) =
        (r' + 2) * T + (signedTags.length + (r' + 1) + 1) := by ring
    refine ((hB ⟨pk, a, st⟩).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge info items =>
      dsimp only
      split_ifs with h
      · have hle : items.length ≤ (r' + 1) * T + (signedTags.length + 1 + r' + 1) := by
          have hc := List.count_le_length (a := info) (l := signedTags)
          omega
        exact (isQueryBounded_saltedPbsVerifyItems (fun p i x => f p i x) pk a info items).mono hle
      · exact .pure false _
    | sign info blinded st' =>
      simpa only [List.length_cons] using
        isQueryBounded_saltedPbsOmufLoop f pk a hB r' (info :: signedTags)
          (some (st', (f pk info).symm blinded))

/-- `saltedPbsOmufExperiment f q` lifts a per-round `T`-query adversary to a
`((q + 1) * (T + 1))`-query experiment. -/
public theorem isQueryBounded_saltedPbsOmufExperiment {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    {q T : ℕ} (f : PK → Info → (G ≃+ G))
    {B : SaltedPBSOnline PK Salt Info M G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPbsOmufExperiment f q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedPbsOmufExperiment
  have hrew : (q + 1) * T + (0 + q + 1) = (q + 1) * (T + 1) := by ring
  refine ((IsQueryBounded.sample ($ᵗ PK)).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_saltedPbsOmufLoop f pk a hB q [] none).mono ?_
  simpa only [zero_add, List.length_nil] using hrew.le

/-- `saltedPbsKoaExperiment f` lifts a `T`-query key-only adversary to a `(T + 1)`-query
experiment. -/
public theorem isQueryBounded_saltedPbsKoaExperiment {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt]
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq G]
    {T : ℕ} (f : PK → Info → (G ≃+ G))
    {B : SaltedPBSKoaOnline PK Salt Info M G} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPbsKoaExperiment f B).IsQueryBounded (T + 1) := by
  unfold saltedPbsKoaExperiment
  simpa using (IsQueryBounded.sample ($ᵗ PK)).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (hB (pk, a)).bind fun out =>
        (IsQueryBounded.query ⟨a, out.info, out.msg⟩).bind fun _ => .pure _ 0

end Cslib.Crypto.AIROM.SaltedPartBlindSig
