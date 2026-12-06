/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.VSS

/-!
# Feldman Verifiable Secret Sharing in the `(fsmt, fbc)`-Hybrid UC Model

This module formalizes the `n`-party Feldman verifiable secret sharing (VSS) protocol over a
subroutine `(fsmt, fbc)` hybrid network `fvssNet` in this library's call-bounded, statistical,
static-corruption, pull-based UC execution model (`#6043`, `#8377`;
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, after `[Canetti2020]`):

1. **Bitstring share codecs (`ShareCodec`, `shareDom`, `ShareCodec.ofEquiv`, `ShareCodec.ofZMod`):**
   reversible `F ↔ List Bool` encodings for `fsmt`.
2. **Hybrid subroutine `fvssNet`:** bundles the commitment broadcast (`commitBcast : fbc`), `n`
   private dealer-to-party share channels (`shareChan : Fin n → fsmt`), `n` complaint broadcasts
   (`complainBcast : Fin n → fbc`), dealer resolution broadcast (`resolveBcast : fbc`), and `n`
   share-opening broadcasts (`openBcast : Fin n → fbc`).
3. **Feldman VSS protocol (`vssHybrid`, `vssProtocol := compose vssHybrid fvssNet.toProtocol`):**
   implements deal, verification/complaint, resolution, deal finalization, opening, and threshold
   reconstruction (adapting Feldman's 1987 scheme as formalized in `[BonehShoup2023]`, Lemma 22.1,
   Corollary 22.2, and Section 22.5.2), with constant call budgets `Polynomial.C (n + 2)` for
   `vssHybrid` and `Polynomial.C (n + 3)` for `vssProtocol`.
4. **Pure single-step counterparts and closed-evaluation equations (`closeEval_real_*`):** reduces
   single activations of `corruptRouter C (vssProtocol ...)` on party inputs, adversary-routed
   party inputs, scheduling queries, and direct `fvssNet` queries to pure transitions (and the
   dealer's randomness draw).

## Scope and model

Because Feldman's commitment vector publishes `C_0 = s • g`, UC emulation targets `fvssCommitted`
(not `fvssHiding`). Call budgets count oracle queries and coin samples only; local arithmetic and
message sizes are unbounded. Reachability invariants, honest completeness, and UC simulation and
realization against `fvssCommitted` are left to follow-up modules.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Lemma 22.1, Corollary 22.2 (pp. 928–929) and Section 22.5.2
  (pp. 977–978).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework and hybrid
  composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Bitstring share codecs for `fsmt` -/

/-- Reversible encoding between field shares `F` and bitstrings `List Bool` for `fsmt`. -/
structure ShareCodec (F : Type) : Type where
  /-- Encode a field element into a valid channel word. -/
  enc : F → List Bool
  /-- Decode a channel word, returning `none` if malformed. -/
  dec : List Bool → Option F
  /-- Decoding reverses encoding on every field element. -/
  dec_enc : ∀ x : F, dec (enc x) = some x

/-- Channel validity domain for `fsmt`: admits exactly words recognized by `codec.dec`. -/
@[expose] def shareDom {F : Type} (codec : ShareCodec F) (_κ : ℕ) (w : List Bool) : Bool :=
  (codec.dec w).isSome

/-- Canonical unary-length `ShareCodec` on `Fin m`. -/
@[expose] def ShareCodec.ofFin (m : ℕ) : ShareCodec (Fin m) where
  enc i := List.replicate i.val true
  dec w := if h : w.all id ∧ w.length < m then some ⟨w.length, h.2⟩ else none
  dec_enc i := by
    have hall : (List.replicate i.val true).all id = true := by simp [List.all_replicate]
    simp [hall, i.isLt]

/-- Transport a `ShareCodec` across an equivalence `e : F ≃ Fin m`. -/
@[expose] def ShareCodec.ofEquiv {F : Type} {m : ℕ} (e : F ≃ Fin m) : ShareCodec F where
  enc x := (ShareCodec.ofFin m).enc (e x)
  dec w := ((ShareCodec.ofFin m).dec w).map e.symm
  dec_enc x := by simp [(ShareCodec.ofFin m).dec_enc (e x)]

/-- Noncomputable `ShareCodec` for any finite type `F`. -/
@[expose] noncomputable def ShareCodec.ofFintype (F : Type) [Fintype F] : ShareCodec F :=
  ShareCodec.ofEquiv (Fintype.equivFin F)

/-- Computable `ShareCodec` for `ZMod q` (`q ≠ 0`). -/
@[expose] def ShareCodec.ofZMod (q : ℕ) [NeZero q] : ShareCodec (ZMod q) :=
  ShareCodec.ofEquiv
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun i => (i.val : ZMod q)
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }

/-! ### `(fsmt, fbc)` hybrid subroutine functionality `fvssNet` -/

/-- Party-port inputs to the `(fsmt, fbc)` subroutine network `fvssNet`. -/
inductive VSSSubIn (n : ℕ) (F G : Type) (t : ℕ) : Type
  | sendCommit (C : Fin (t + 1) → G)
  | pollCommit
  | sendShare (j : Fin n) (w : List Bool)
  | flushShare (j : Fin n)
  | recvShare
  | sendComplain (b : Bool)
  | pollComplain (j : Fin n)
  | sendResolve (m : Fin n → Option F)
  | pollResolve
  | sendOpen (s : F)
  | pollOpen (j : Fin n)

/-- Party-port outputs of `fvssNet`. -/
inductive VSSSubOut (n : ℕ) (F G : Type) (t : ℕ) : Type
  | commitOut (out : BroadcastOutput (Fin (t + 1) → G))
  | shareOut (w : List Bool)
  | complainOut (out : BroadcastOutput Bool)
  | resolveOut (out : BroadcastOutput (Fin n → Option F))
  | openOut (out : BroadcastOutput F)

/-- Network backdoor queries of `fvssNet`, forwarding to each underlying `fbc` and `fsmt` box. -/
inductive VSSNetBackQ (n : ℕ) (F G : Type) (t : ℕ) : Type
  | commitB (q : BroadcastBackQ n (Fin (t + 1) → G))
  | shareB (j : Fin n) (q : SmtBackdoor)
  | complainB (j : Fin n) (q : BroadcastBackQ n Bool)
  | resolveB (q : BroadcastBackQ n (Fin n → Option F))
  | openB (j : Fin n) (q : BroadcastBackQ n F)

/-- Network backdoor replies of `fvssNet`. -/
inductive VSSNetBackR (n : ℕ) (F G : Type) (t : ℕ) : Type
  | commitR (r : BroadcastBackR n (Fin (t + 1) → G))
  | shareR (r : SmtStatus)
  | complainR (r : BroadcastBackR n Bool)
  | resolveR (r : BroadcastBackR n (Fin n → Option F))
  | openR (r : BroadcastBackR n F)

/-- Combined state of the `(fsmt, fbc)` subroutine network `fvssNet`. -/
structure VSSNetState (n : ℕ) (F G : Type) (t : ℕ) : Type where
  /-- Dealer's Feldman commitment broadcast channel. -/
  commitBcast : BroadcastState n (Fin (t + 1) → G)
  /-- Private `fsmt` channels from `dealer` to each party `j`. -/
  shareChan : Fin n → SmtState
  /-- Per-party share complaint broadcast channels (`false` = ok, `true` = bad share). -/
  complainBcast : Fin n → BroadcastState n Bool
  /-- Dealer's complaint-resolution broadcast channel. -/
  resolveBcast : BroadcastState n (Fin n → Option F)
  /-- Per-party share-opening broadcast channels for reconstruction. -/
  openBcast : Fin n → BroadcastState n F

/-- Initial state of `fvssNet` at security parameter `κ` and static corruption set `C`. -/
@[expose] def VSSNetState.init (n : ℕ) (dealer : Fin n) (F G : Type) (t κ : ℕ)
    (C : Finset (Fin n)) : VSSNetState n F G t where
  commitBcast := { senderCorrupt := decide (dealer ∈ C) }
  shareChan _ := { secParam := κ }
  complainBcast j := { senderCorrupt := decide (j ∈ C) }
  resolveBcast := { senderCorrupt := decide (dealer ∈ C) }
  openBcast j := { senderCorrupt := decide (j ∈ C) }

/-- Party-port transition of `fvssNet`. -/
@[expose] def VSSNetState.onInput {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (i : Fin n) (x : VSSSubIn n F G t) (s : VSSNetState n F G t) :
    Option (VSSSubOut n F G t) × VSSNetState n F G t :=
  match x with
  | .sendCommit C_vec =>
    let res := s.commitBcast.onInput dealer i (.broadcast C_vec)
    (res.1.map .commitOut, { s with commitBcast := res.2 })
  | .pollCommit =>
    let res := s.commitBcast.onInput dealer i .poll
    (res.1.map .commitOut, { s with commitBcast := res.2 })
  | .sendShare j w =>
    if i = dealer then
      let res := SmtState.input (shareDom codec) 0 (.send w) (s.shareChan j)
      (none, { s with shareChan := Function.update s.shareChan j res.2 })
    else (none, s)
  | .flushShare j =>
    if i = dealer then
      let res := SmtState.input (shareDom codec) 0 .recv (s.shareChan j)
      (none, { s with shareChan := Function.update s.shareChan j res.2 })
    else (none, s)
  | .recvShare =>
    let res := SmtState.input (shareDom codec) 1 .recv (s.shareChan i)
    (res.1.map .shareOut, { s with shareChan := Function.update s.shareChan i res.2 })
  | .sendComplain b =>
    let res := (s.complainBcast i).onInput i i (.broadcast b)
    (res.1.map .complainOut,
      { s with complainBcast := Function.update s.complainBcast i res.2 })
  | .pollComplain j =>
    let res := (s.complainBcast j).onInput j i .poll
    (res.1.map .complainOut, s)
  | .sendResolve m =>
    let res := s.resolveBcast.onInput dealer i (.broadcast m)
    (res.1.map .resolveOut, { s with resolveBcast := res.2 })
  | .pollResolve =>
    let res := s.resolveBcast.onInput dealer i .poll
    (res.1.map .resolveOut, { s with resolveBcast := res.2 })
  | .sendOpen v =>
    let res := (s.openBcast i).onInput i i (.broadcast v)
    (res.1.map .openOut, { s with openBcast := Function.update s.openBcast i res.2 })
  | .pollOpen j =>
    let res := (s.openBcast j).onInput j i .poll
    (res.1.map .openOut, s)

/-- Backdoor transition of `fvssNet`. -/
@[expose] def VSSNetState.onBackdoor {n : ℕ} {F G : Type} {t : ℕ} (q : VSSNetBackQ n F G t)
    (s : VSSNetState n F G t) : VSSNetBackR n F G t × VSSNetState n F G t :=
  match q with
  | .commitB bq =>
    let res := s.commitBcast.onBackdoor bq
    (.commitR res.1, { s with commitBcast := res.2 })
  | .shareB j sq =>
    let res := SmtState.backdoor sq (s.shareChan j)
    (.shareR res.1, { s with shareChan := Function.update s.shareChan j res.2 })
  | .complainB j bq =>
    let res := (s.complainBcast j).onBackdoor bq
    (.complainR res.1, { s with complainBcast := Function.update s.complainBcast j res.2 })
  | .resolveB bq =>
    let res := s.resolveBcast.onBackdoor bq
    (.resolveR res.1, { s with resolveBcast := res.2 })
  | .openB j bq =>
    let res := (s.openBcast j).onBackdoor bq
    (.openR res.1, { s with openBcast := Function.update s.openBcast j res.2 })

/-- Combined `(fsmt, fbc)` hybrid subroutine functionality for Feldman VSS. -/
@[expose] def fvssNet (n : ℕ) (dealer : Fin n) (F G : Type) (t : ℕ) (codec : ShareCodec F) :
    IdealFunctionality n (VSSSubIn n F G t) (VSSSubOut n F G t)
      (VSSNetBackQ n F G t) (VSSNetBackR n F G t) where
  State := VSSNetState n F G t
  init κ C := pure (VSSNetState.init n dealer F G t κ C)
  onInput i x s := pure (s.onInput dealer codec i x)
  onBackdoor q s := pure (s.onBackdoor q)

/-! ### Feldman VSS hybrid protocol `vssHybrid` and `vssProtocol` -/

/-- Network scheduling queries of `vssHybrid`. -/
inductive VSSHybridNetQ (n : ℕ) : Type
  | stepDealer
  | stepPartyCheck (i : Fin n)
  | stepDealerResolve
  | stepFinishDeal (i : Fin n)
  | stepOpen (i : Fin n)
  | stepFinishOpen (i : Fin n)
  deriving DecidableEq, Repr

/-- Network acknowledgement reply of `vssHybrid`. -/
inductive VSSHybridNetR : Type
  | ack
  deriving DecidableEq, Repr

/-- Full network query type of `vssProtocol`. -/
abbrev VSSFullNetQ (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  VSSHybridNetQ n ⊕ RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t)

/-- Full network reply type of `vssProtocol`. -/
abbrev VSSFullNetR (n : ℕ) (F G : Type) (t : ℕ) : Type :=
  VSSHybridNetR ⊕ RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t)

/-- Environment execution spec of `vssProtocol` with `dummyAdversary`. -/
abbrev VSSExecSpec (n : ℕ) (F G : Type) (t : ℕ) :
    (Fin n × VSSInput F) ⊕ RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t) → Type :=
  execSpec n (VSSInput F) (VSSOutput F)
    (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G t))
    (RoutedNetR (VSSOutput F) (VSSFullNetR n F G t))

/-- Local state of all honest parties in `vssHybrid`. -/
structure VSSHybridState (n : ℕ) (F G : Type) [Field F] (params : Shamir.Params F (Fin n)) :
    Type where
  /-- Dealer's write-once secret input. -/
  dealerInput : Option F := none
  /-- Lazily sampled Shamir randomness when the honest dealer sends shares. -/
  dealerRand : Option (Shamir.Randomness params) := none
  /-- Whether the honest dealer has broadcast its commitment and sent initial shares. -/
  dealerSent : Bool := false
  /-- Whether the honest dealer has broadcast complaint-resolution shares. -/
  dealerResolved : Bool := false
  /-- Whether party `i` has verified/complained on its initial share. -/
  checked : Fin n → Bool := fun _ => false
  /-- Party `i`'s current verified share (updated upon resolution if complained). -/
  partyShare : Fin n → Option F := fun _ => none
  /-- Party `i`'s deal output (`some true` = `.dealt`, `some false` = `.aborted`). -/
  dealOut : Fin n → Option Bool := fun _ => none
  /-- Agreed commitment vector stored upon `.dealt`. -/
  dealCommit : Fin n → Option (Fin (params.threshold + 1) → G) := fun _ => none
  /-- Whether party `i` has requested secret reconstruction. -/
  openReq : Fin n → Bool := fun _ => false
  /-- Whether party `i` has broadcast its opening share. -/
  openSent : Fin n → Bool := fun _ => false
  /-- Party `i`'s reconstructed secret. -/
  openOut : Fin n → Option F := fun _ => none

/-- Party `i`'s output view when polling `vssHybrid`. -/
@[expose] def VSSHybridState.partyView {n : ℕ} {F G : Type} [Field F]
    {params : Shamir.Params F (Fin n)} (i : Fin n) (st : VSSHybridState n F G params) :
    Option (VSSOutput F) :=
  match st.openOut i with
  | some v => some (.reconstructed v)
  | none =>
    match st.dealOut i with
    | some true => some .dealt
    | some false => some .aborted
    | none => none

/-- Whether any party filed a share complaint (`some true`). -/
@[expose] def hasComplaint {n : ℕ} (compl : Fin n → Option Bool) : Bool :=
  (List.finRange n).any fun j => compl j == some true

/-- Check that every complaining party `j` receives a Feldman-verified share in `res`. -/
@[expose] def validResMap {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C_vec : Fin (params.threshold + 1) → G) (compl : Fin n → Option Bool)
    (res : Fin n → Option F) : Bool :=
  (List.finRange n).all fun j =>
    if compl j == some true then
      match res j with
      | some σ => decide (Shamir.Feldman.verifyShare params g C_vec j σ)
      | none => false
    else true

/-- Lift a single party-port query on `fvssNet` into `ProbOracleComp`. -/
@[expose] def vssQuery {n : ℕ} {F G : Type} {t : ℕ} (q : Fin n × VSSSubIn n F G t) :
    ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t))
      (Option (VSSSubOut n F G t)) :=
  ProbOracleComp.query (spec := partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) q

/-- Send encoded shares `σ j` for `j ∈ ps` over `shareChan j`. -/
@[expose] def sendSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) (codec : ShareCodec F)
    (σ : Fin n → F) :
    List (Fin n) →
      ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) Unit
  | [] => pure ()
  | j :: rest => do
    let _ ← vssQuery (dealer, .sendShare j (codec.enc (σ j)))
    sendSharesProg dealer codec σ rest

/-- Re-activate sender side of `shareChan j` for `j ∈ ps` to make late-armed channels live. -/
@[expose] def flushSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) :
    List (Fin n) →
      ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) Unit
  | [] => pure ()
  | j :: rest => do
    let _ ← vssQuery (dealer, .flushShare j)
    flushSharesProg dealer rest

/-- Poll `complainBcast j` for every `j ∈ ps`; returns `some compl` iff all delivered. -/
@[expose] def pollComplainAllProg {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) :
    List (Fin n) →
      ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t))
        (Option (Fin n → Option Bool))
  | [] => pure (some fun _ => none)
  | j :: rest => do
    let r ← vssQuery (i, .pollComplain j)
    let tl? ← pollComplainAllProg i rest
    match r, tl? with
    | some (.complainOut (.delivered b?)), some f => pure (some (Function.update f j b?))
    | _, _ => pure none

/-- Poll `openBcast j` for every `j ∈ ps`, collecting delivered shares. -/
@[expose] def pollOpenSharesProg {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) :
    List (Fin n) →
      ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) (Fin n → Option F)
  | [] => pure (fun _ => none)
  | j :: rest => do
    let r ← vssQuery (i, .pollOpen j)
    let f ← pollOpenSharesProg i rest
    match r with
    | some (.openOut (.delivered (some v))) => pure (Function.update f j (some v))
    | _ => pure (Function.update f j none)

/-- Filter `shares` to Feldman-verified shares against `C_vec` and reconstruct if `|J| ≥ t + 1`. -/
@[expose] noncomputable def reconstructFromOpens {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (C_vec : Fin (params.threshold + 1) → G) (shares : Fin n → Option F) : Option F :=
  let ver : Fin n → Option F := fun j =>
    match shares j with
    | some σ => if Shamir.Feldman.verifyShare params g C_vec j σ then some σ else none
    | none => none
  let J : Finset (Fin n) := Finset.univ.filter fun j => (ver j).isSome
  if params.threshold + 1 ≤ J.card then
    some (Shamir.reconstruct params J fun j => (ver j.val).getD 0)
  else none

/-- Hybrid step for `stepPartyCheck i` given commit/share replies. -/
@[expose] def partyCheckStep {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (i : Fin n)
    (st : VSSHybridState n F G params)
    (rc? rs? : Option (VSSSubOut n F G params.threshold)) :
    ProbOracleComp (partySpec n (VSSSubIn n F G params.threshold)
      (VSSSubOut n F G params.threshold)) (VSSHybridNetR × VSSHybridState n F G params) :=
  match rc?, rs? with
  | some (.commitOut (.delivered (some C_vec))), some (.shareOut w) =>
    match codec.dec w with
    | some σ =>
      if Shamir.Feldman.verifyShare params g C_vec i σ then do
        let _ ← vssQuery (i, .sendComplain false)
        return (.ack,
          { st with
              checked := Function.update st.checked i true
              partyShare := Function.update st.partyShare i (some σ) })
      else do
        let _ ← vssQuery (i, .sendComplain true)
        return (.ack, { st with checked := Function.update st.checked i true })
    | none => do
      let _ ← vssQuery (i, .sendComplain true)
      return (.ack, { st with checked := Function.update st.checked i true })
  | _, _ => pure (.ack, st)

/-- Pure state update for `stepFinishDeal i` once commit/complaints/resolution are polled. -/
@[expose] def finishDealOfReplies {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (i : Fin n)
    (st : VSSHybridState n F G params)
    (C_vec : Fin (params.threshold + 1) → G) (compl : Fin n → Option Bool)
    (rr? : Option (VSSSubOut n F G params.threshold)) : VSSHybridState n F G params :=
  match rr? with
  | some (.resolveOut (.delivered none)) =>
    { st with dealOut := Function.update st.dealOut i (some false) }
  | some (.resolveOut (.delivered (some resMap))) =>
    if validResMap params g C_vec compl resMap then
      let share' := if compl i == some true then resMap i else st.partyShare i
      { st with
          partyShare := Function.update st.partyShare i share'
          dealOut := Function.update st.dealOut i (some true)
          dealCommit := Function.update st.dealCommit i (some C_vec) }
    else { st with dealOut := Function.update st.dealOut i (some false) }
  | _ => st

/-- Hybrid dealer step (`stepDealer`): flushes late channels or broadcasts commitment and deals
shares. -/
@[expose] noncomputable def handleStepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSHybridState n F G params) :
    ProbOracleComp (partySpec n (VSSSubIn n F G params.threshold)
      (VSSSubOut n F G params.threshold)) (VSSHybridNetR × VSSHybridState n F G params) :=
  if dealer ∈ C then pure (.ack, st)
  else if st.dealerSent then do
    let _ ← flushSharesProg dealer (List.finRange n)
    return (.ack, st)
  else match st.dealerInput with
    | none => pure (.ack, st)
    | some s => do
      let r ← ProbOracleComp.sample (ProbComp.uniform (Shamir.Randomness params))
      let _ ← vssQuery (dealer, .sendCommit (Shamir.Feldman.commit params g r s))
      let _ ← sendSharesProg dealer codec (Shamir.share params r s) (List.finRange n)
      return (.ack, { st with dealerRand := some r, dealerSent := true })

/-- Hybrid deal-finalization step (`stepFinishDeal`): polls commit, complaints, and dealer
resolution. -/
@[expose] noncomputable def handleStepFinishDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (C : Finset (Fin n))
    (i : Fin n) (st : VSSHybridState n F G params) :
    ProbOracleComp (partySpec n (VSSSubIn n F G params.threshold)
      (VSSSubOut n F G params.threshold)) (VSSHybridNetR × VSSHybridState n F G params) :=
  if i ∈ C || (st.dealOut i).isSome then pure (.ack, st)
  else do
    let rc? ← vssQuery (i, .pollCommit)
    match rc? with
    | some (.commitOut (.delivered none)) =>
      return (.ack, { st with dealOut := Function.update st.dealOut i (some false) })
    | some (.commitOut (.delivered (some C_vec))) =>
      let mCompl ← pollComplainAllProg i (List.finRange n)
      match mCompl with
      | none => return (.ack, st)
      | some compl =>
        if !hasComplaint compl then
          return (.ack,
            { st with
                dealOut := Function.update st.dealOut i (some true)
                dealCommit := Function.update st.dealCommit i (some C_vec) })
        else
          let rr? ← vssQuery (i, .pollResolve)
          return (.ack, finishDealOfReplies params g i st C_vec compl rr?)
    | _ => return (.ack, st)

/-- Hybrid Feldman VSS protocol `vssHybrid` over `fvssNet`. -/
@[expose] noncomputable def vssHybrid (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    HybridProtocol n (VSSInput F) (VSSOutput F) (VSSHybridNetQ n) VSSHybridNetR
      (VSSSubIn n F G params.threshold) (VSSSubOut n F G params.threshold) := fun _ C => {
  State := VSSHybridState n F G params
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else match x with
        | .deal s =>
          if i = dealer && st.dealerInput.isNone && !st.dealerSent then
            pure (none, { st with dealerInput := some s })
          else pure (none, st)
        | .openReq =>
          if st.dealOut i = some true then
            pure (none, { st with openReq := Function.update st.openReq i true })
          else pure (none, st)
        | .poll => pure (st.partyView i, st)
    | .inr .stepDealer => fun st => handleStepDealer dealer params g codec C st
    | .inr (.stepPartyCheck i) => fun st =>
      if i ∈ C || st.checked i then pure (.ack, st)
      else do
        let rc? ← vssQuery (i, .pollCommit)
        let rs? ← vssQuery (i, .recvShare)
        partyCheckStep params g codec i st rc? rs?
    | .inr .stepDealerResolve => fun st =>
      if dealer ∈ C || st.dealerResolved then pure (.ack, st)
      else match st.dealerInput, st.dealerRand with
        | some s, some r => do
          let mCompl ← pollComplainAllProg dealer (List.finRange n)
          match mCompl with
          | none => return (.ack, st)
          | some compl =>
            if hasComplaint compl then
              let resMap : Fin n → Option F := fun j =>
                if compl j == some true then some (Shamir.share params r s j) else none
              let _ ← vssQuery (dealer, .sendResolve resMap)
              return (.ack, { st with dealerResolved := true })
            else return (.ack, st)
        | _, _ => pure (.ack, st)
    | .inr (.stepFinishDeal i) => fun st => handleStepFinishDeal params g C i st
    | .inr (.stepOpen i) => fun st =>
      if i ∈ C || !st.openReq i || st.openSent i then pure (.ack, st)
      else if st.dealOut i = some true then
        match st.partyShare i with
        | some σ => do
          let _ ← vssQuery (i, .sendOpen σ)
          return (.ack, { st with openSent := Function.update st.openSent i true })
        | none => pure (.ack, st)
      else pure (.ack, st)
    | .inr (.stepFinishOpen i) => fun st =>
      if i ∈ C || !st.openReq i || (st.openOut i).isSome then pure (.ack, st)
      else match st.dealOut i, st.dealCommit i with
        | some true, some C_vec => do
          let shares ← pollOpenSharesProg i (List.finRange n)
          match reconstructFromOpens params g C_vec shares with
          | some v => return (.ack, { st with openOut := Function.update st.openOut i (some v) })
          | none => return (.ack, st)
        | _, _ => pure (.ack, st) }

/-- Composed `n`-party Feldman VSS protocol in the `(fsmt, fbc)`-hybrid model. -/
@[expose] noncomputable def vssProtocol (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    Protocol n (VSSInput F) (VSSOutput F) (VSSFullNetQ n F G params.threshold)
      (VSSFullNetR n F G params.threshold) :=
  compose (vssHybrid n dealer F G params g codec)
    (fvssNet n dealer F G params.threshold codec).toProtocol

/-! ### Call budgets -/

/-- `fvssNet` has call budget `0`. -/
theorem fvssNet_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type) (t : ℕ)
    (codec : ShareCodec F) : (fvssNet n dealer F G t codec).toProtocol.PolyBounded 0 := by
  intro κ C; rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_uniform {α : Type} [Fintype α] [Nonempty α] :
    (ProbComp.uniform α).IsQueryBounded 1 := by
  rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map, OracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query _

private theorem isQueryBounded_vssQuery {n : ℕ} {F G : Type} {t : ℕ}
    (q : Fin n × VSSSubIn n F G t) : OracleComp.IsQueryBounded (vssQuery q) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)

private theorem isQueryBounded_sendSharesProg {n : ℕ} {F G : Type} {t : ℕ}
    (dealer : Fin n) (codec : ShareCodec F) (σ : Fin n → F) (ps : List (Fin n)) :
    OracleComp.IsQueryBounded (sendSharesProg (t := t) (G := G) dealer codec σ ps) ps.length := by
  induction ps with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons j rest ih =>
    simpa [sendSharesProg, Nat.add_comm] using
      (isQueryBounded_vssQuery (dealer, VSSSubIn.sendShare j (codec.enc (σ j)))).bind
        fun _ => ih

private theorem isQueryBounded_flushSharesProg {n : ℕ} {F G : Type} {t : ℕ}
    (dealer : Fin n) (ps : List (Fin n)) :
    OracleComp.IsQueryBounded (flushSharesProg (F := F) (G := G) (t := t) dealer ps) ps.length := by
  induction ps with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons j rest ih =>
    simpa [flushSharesProg, Nat.add_comm] using
      (isQueryBounded_vssQuery (dealer, VSSSubIn.flushShare j)).bind fun _ => ih

private theorem isQueryBounded_pollComplainAllProg {n : ℕ} {F G : Type} {t : ℕ}
    (i : Fin n) (ps : List (Fin n)) :
    OracleComp.IsQueryBounded (pollComplainAllProg (F := F) (G := G) (t := t) i ps) ps.length := by
  induction ps with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons j rest ih =>
    have hstep : OracleComp.IsQueryBounded
        (pollComplainAllProg (F := F) (G := G) (t := t) i (j :: rest)) (1 + rest.length) := by
      refine (isQueryBounded_vssQuery (i, VSSSubIn.pollComplain j)).bind fun r =>
        ih.bind (m := 0) fun tl? => ?_
      rcases r with _ | o <;> [exact OracleComp.IsCostBounded.pure _ 0;
        cases o <;> cases tl? <;> exact OracleComp.IsCostBounded.pure _ 0]
    simpa only [List.length_cons, Nat.add_comm] using hstep

private theorem isQueryBounded_pollOpenSharesProg {n : ℕ} {F G : Type} {t : ℕ}
    (i : Fin n) (ps : List (Fin n)) :
    OracleComp.IsQueryBounded (pollOpenSharesProg (F := F) (G := G) (t := t) i ps) ps.length := by
  induction ps with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons j rest ih =>
    have hstep : OracleComp.IsQueryBounded
        (pollOpenSharesProg (F := F) (G := G) (t := t) i (j :: rest)) (1 + rest.length) := by
      refine (isQueryBounded_vssQuery (i, VSSSubIn.pollOpen j)).bind fun r =>
        ih.bind (m := 0) fun f => ?_
      rcases r with _ | (_ | _ | _ | _ | ⟨_ | ⟨_⟩⟩) <;> exact OracleComp.IsCostBounded.pure _ 0
    simpa only [List.length_cons, Nat.add_comm] using hstep

private theorem isQueryBounded_handleStepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (C : Finset (Fin n)) (st : VSSHybridState n F G params) :
    OracleComp.IsQueryBounded (handleStepDealer dealer params g codec C st) (n + 2) := by
  dsimp only [handleStepDealer]; split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · exact ((isQueryBounded_flushSharesProg dealer (List.finRange n)).bind (m := 0)
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono
      (by simp only [List.length_finRange]; omega)
  · cases st.dealerInput with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some s =>
      refine ((Machine.isQueryBounded_sample isQueryBounded_uniform).bind fun r =>
        (isQueryBounded_vssQuery _).bind fun _ =>
        (isQueryBounded_sendSharesProg dealer codec (Shamir.share params r s)
          (List.finRange n)).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
      simp only [List.length_finRange]; omega

private theorem isQueryBounded_handleStepFinishDeal {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (C : Finset (Fin n)) (i : Fin n) (st : VSSHybridState n F G params) :
    OracleComp.IsQueryBounded (handleStepFinishDeal params g C i st) (n + 2) := by
  have hn : 0 < n := Fin.pos dealer
  dsimp only [handleStepFinishDeal]; split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ((isQueryBounded_vssQuery (i, VSSSubIn.pollCommit)).bind (m := n + 1) fun rc? =>
        ?_).mono (by omega)
    rcases rc? with _ | ⟨⟨_ | ⟨_⟩⟩ | _ | _ | _ | _⟩ <;>
      try exact OracleComp.IsCostBounded.pure _ (n + 1)
    refine ((isQueryBounded_pollComplainAllProg i (List.finRange n)).bind (m := 1) fun m =>
      ?_).mono (by simp only [List.length_finRange]; omega)
    cases m with
    | none => exact OracleComp.IsCostBounded.pure _ 1
    | some _ =>
      dsimp only; split_ifs
      · exact OracleComp.IsCostBounded.pure _ 1
      · exact (isQueryBounded_vssQuery _).bind (m := 0) fun _ =>
          OracleComp.IsCostBounded.pure _ 0

private theorem isQueryBounded_partyCheckStep {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (st : VSSHybridState n F G params)
    (rc? rs? : Option (VSSSubOut n F G params.threshold)) :
    OracleComp.IsQueryBounded (partyCheckStep params g codec i st rc? rs?) 1 := by
  dsimp only [partyCheckStep]
  rcases rc? with _ | ⟨⟨_ | ⟨_⟩⟩ | _ | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ 1
  rcases rs? with _ | ⟨_ | w | _ | _ | _⟩ <;> try exact OracleComp.IsCostBounded.pure _ 1
  dsimp only
  cases codec.dec w with
  | none =>
    exact (isQueryBounded_vssQuery _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0
  | some _ =>
    dsimp only
    split_ifs <;>
      exact (isQueryBounded_vssQuery _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Every activation of `vssHybrid` makes at most `n + 2` calls. -/
theorem vssHybrid_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    (vssHybrid n dealer F G params g codec).PolyBounded (Polynomial.C (n + 2)) := by
  have hn : 0 < n := Fin.pos dealer
  intro κ C; rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | qNet
  · cases x <;> (dsimp only [vssHybrid, StateT.run]; repeat' split_ifs) <;>
      exact OracleComp.IsCostBounded.pure _ _
  · cases qNet with
    | stepDealer => exact isQueryBounded_handleStepDealer dealer params g codec C st
    | stepPartyCheck i =>
      dsimp only [vssHybrid, StateT.run]; split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · refine ((isQueryBounded_vssQuery _).bind fun rc? =>
          (isQueryBounded_vssQuery _).bind fun rs? =>
            isQueryBounded_partyCheckStep params g codec i st rc? rs?).mono (by omega)
    | stepDealerResolve =>
      dsimp only [vssHybrid, StateT.run]; split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · cases st.dealerInput <;> cases st.dealerRand <;> try exact OracleComp.IsCostBounded.pure _ _
        refine ((isQueryBounded_pollComplainAllProg dealer (List.finRange n)).bind (m := 1) fun m =>
          ?_).mono (by simp only [List.length_finRange]; omega)
        cases m with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some _ =>
          dsimp only; split_ifs
          · exact (isQueryBounded_vssQuery _).bind (m := 0) fun _ =>
              OracleComp.IsCostBounded.pure _ 0
          · exact OracleComp.IsCostBounded.pure _ 1
    | stepFinishDeal i => exact isQueryBounded_handleStepFinishDeal dealer params g C i st
    | stepOpen i =>
      dsimp only [vssHybrid, StateT.run]; split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · cases st.partyShare i <;>
          [exact OracleComp.IsCostBounded.pure _ _;
           exact ((isQueryBounded_vssQuery _).bind (m := 0) fun _ =>
             OracleComp.IsCostBounded.pure _ 0).mono (by omega)]
      · exact OracleComp.IsCostBounded.pure _ _
    | stepFinishOpen i =>
      dsimp only [vssHybrid, StateT.run]; split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · cases st.dealOut i <;> try exact OracleComp.IsCostBounded.pure _ _
        case some b =>
          cases b <;> try exact OracleComp.IsCostBounded.pure _ _
          cases st.dealCommit i <;> try exact OracleComp.IsCostBounded.pure _ _
          case some C_vec =>
            refine ((isQueryBounded_pollOpenSharesProg i (List.finRange n)).bind (m := 0)
              fun shares => by
                cases reconstructFromOpens params g C_vec shares <;>
                  exact OracleComp.IsCostBounded.pure _ 0).mono
              (by simp only [List.length_finRange]; omega)

/-- `vssProtocol` has constant polynomial call budget `Polynomial.C (n + 3)`. -/
theorem vssProtocol_polyBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    (vssProtocol n dealer F G params g codec).PolyBounded (Polynomial.C (n + 3)) :=
  (compose_polyBounded (vssHybrid_polyBounded n dealer F G params g codec)
    (fvssNet_polyBounded n dealer F G params.threshold codec)).mono fun _ => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_zero, add_zero]
    omega

/-! ### Pure single-step counterparts and `closeEval` laws -/

/-- Pure update on `shareChan` sending shares `σ j` for `j ∈ ps`. -/
@[expose] def sendSharesNet {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) (codec : ShareCodec F)
    (σ : Fin n → F) (ps : List (Fin n)) (stN : VSSNetState n F G t) : VSSNetState n F G t :=
  ps.foldl (fun s j => (s.onInput dealer codec dealer (.sendShare j (codec.enc (σ j)))).2) stN

/-- Pure update on `shareChan` flushing `live` flags for `j ∈ ps`. -/
@[expose] def flushSharesNet {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n) (codec : ShareCodec F)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) : VSSNetState n F G t :=
  ps.foldl (fun s j => (s.onInput dealer codec dealer (.flushShare j)).2) stN

/-- Pure dealer step for fixed randomness `r`. -/
@[expose] noncomputable def stepDealerWithRand {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (r : Shamir.Randomness params) (s : F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  let stN₁ := (stN.onInput dealer codec dealer
    (.sendCommit (Shamir.Feldman.commit params g r s))).2
  ({ stH with dealerRand := some r, dealerSent := true },
    sendSharesNet dealer codec (Shamir.share params r s) (List.finRange n) stN₁)

/-- Pure `stepPartyCheck i` given `(stH, stN)`. -/
@[expose] def stepPartyCheckPure {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if stH.checked i then (stH, stN)
  else
    let rc := stN.onInput dealer codec i .pollCommit
    let rs := rc.2.onInput dealer codec i .recvShare
    match rc.1, rs.1 with
    | some (.commitOut (.delivered (some C_vec))), some (.shareOut w) =>
      match codec.dec w with
      | some σ =>
        if Shamir.Feldman.verifyShare params g C_vec i σ then
          ({ stH with
              checked := Function.update stH.checked i true
              partyShare := Function.update stH.partyShare i (some σ) },
            (rs.2.onInput dealer codec i (.sendComplain false)).2)
        else
          ({ stH with checked := Function.update stH.checked i true },
            (rs.2.onInput dealer codec i (.sendComplain true)).2)
      | none =>
        ({ stH with checked := Function.update stH.checked i true },
          (rs.2.onInput dealer codec i (.sendComplain true)).2)
    | _, _ => (stH, rs.2)

/-- Pure read of all `n` `complainBcast` outcomes delivered to party `i`. -/
@[expose] def pollComplainMap {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) (stN : VSSNetState n F G t) :
    Option (Fin n → Option Bool) :=
  if ∀ j : Fin n, i ∈ (stN.complainBcast j).delivered ∧ (stN.complainBcast j).outcome.isSome then
    some fun j => (stN.complainBcast j).outcome.getD none
  else none

/-- Pure `stepDealerResolve` given `(stH, stN)`. -/
@[expose] noncomputable def stepDealerResolvePure {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if stH.dealerResolved then (stH, stN)
  else match stH.dealerInput, stH.dealerRand with
    | some s, some r =>
      match pollComplainMap dealer stN with
      | some compl =>
        if hasComplaint compl then
          let resMap : Fin n → Option F := fun j =>
            if compl j == some true then some (Shamir.share params r s j) else none
          ({ stH with dealerResolved := true },
            (stN.onInput dealer codec dealer (.sendResolve resMap)).2)
        else (stH, stN)
      | none => (stH, stN)
    | _, _ => (stH, stN)

/-- Pure `stepFinishDeal i` given `(stH, stN)`. -/
@[expose] def stepFinishDealPure {n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if (stH.dealOut i).isSome then (stH, stN)
  else
    let rc := stN.onInput dealer codec i .pollCommit
    match rc.1 with
    | some (.commitOut (.delivered none)) =>
      ({ stH with dealOut := Function.update stH.dealOut i (some false) }, rc.2)
    | some (.commitOut (.delivered (some C_vec))) =>
      match pollComplainMap i rc.2 with
      | none => (stH, rc.2)
      | some compl =>
        if !hasComplaint compl then
          ({ stH with
              dealOut := Function.update stH.dealOut i (some true)
              dealCommit := Function.update stH.dealCommit i (some C_vec) }, rc.2)
        else
          let rr := rc.2.onInput dealer codec i .pollResolve
          (finishDealOfReplies params g i stH C_vec compl rr.1, rr.2)
    | _ => (stH, rc.2)

/-- Pure `stepOpen i` given `(stH, stN)`. -/
@[expose] def stepOpenPure {n : ℕ} {F G : Type} [Field F] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (codec : ShareCodec F) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if !stH.openReq i || stH.openSent i then (stH, stN)
  else if stH.dealOut i = some true then
    match stH.partyShare i with
    | some σ =>
      ({ stH with openSent := Function.update stH.openSent i true },
        (stN.onInput dealer codec i (.sendOpen σ)).2)
    | none => (stH, stN)
  else (stH, stN)

/-- Pure read of all `n` `openBcast` values already delivered to party `i`. -/
@[expose] def pollOpenMap {n : ℕ} {F G : Type} {t : ℕ} (i : Fin n) (stN : VSSNetState n F G t) :
    Fin n → Option F := fun j =>
  if i ∈ (stN.openBcast j).delivered then (stN.openBcast j).outcome.getD none else none

/-- Pure `stepFinishOpen i` given `(stH, stN)`. -/
@[expose] noncomputable def stepFinishOpenPure {n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    VSSHybridState n F G params × VSSNetState n F G params.threshold :=
  if !stH.openReq i || (stH.openOut i).isSome then (stH, stN)
  else match stH.dealOut i, stH.dealCommit i with
    | some true, some C_vec =>
      match reconstructFromOpens params g C_vec (pollOpenMap i stN) with
      | some v => ({ stH with openOut := Function.update stH.openOut i (some v) }, stN)
      | none => (stH, stN)
    | _, _ => (stH, stN)

/-- Pure routed step of `fvssNet` under static corruption set `C`. -/
@[expose] def VSSNetState.stepRouted {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (C : Finset (Fin n))
    (q : RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
    (stN : VSSNetState n F G t) :
    RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t) × VSSNetState n F G t :=
  routedPure C (fun i x s => s.onInput dealer codec i x) (fun b s => s.onBackdoor b) q stN

private theorem runFrom_queryParty {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (x : VSSSubIn n F G t) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (queryParty i x) stN =
      pure (stN.onInput dealer codec i x) := by
  erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem C _ hi]; rfl

private theorem runFrom_liftParty_dealerInList {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (f : Fin n → VSSSubIn n F G t)
    (prog : List (Fin n) →
      ProbOracleComp (partySpec n (VSSSubIn n F G t) (VSSSubOut n F G t)) Unit)
    (hnil : prog [] = pure ())
    (hcons : ∀ j rest, prog (j :: rest) = vssQuery (dealer, f j) >>= fun _ => prog rest)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t)) (prog ps)) stN =
      pure ((), ps.foldl (fun s j => (s.onInput dealer codec dealer (f j)).2) stN) := by
  induction ps generalizing stN with
  | nil => rw [hnil]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
  | cons j rest ih =>
    rw [hcons]; dsimp only [List.foldl]
    erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
      runFrom_queryParty dealer codec κ C hd, pure_bind]
    exact ih _

private theorem runFrom_liftParty_sendSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C) (σ : Fin n → F)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (sendSharesProg (G := G) (t := t) dealer codec σ ps)) stN =
      pure ((), sendSharesNet dealer codec σ ps stN) :=
  runFrom_liftParty_dealerInList dealer codec κ C hd
    (fun j => .sendShare j (codec.enc (σ j))) _ rfl (fun _ _ => rfl) ps stN

private theorem runFrom_liftParty_flushSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (hd : dealer ∉ C)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (flushSharesProg (F := F) (G := G) (t := t) dealer ps)) stN =
      pure ((), flushSharesNet dealer codec ps stN) :=
  runFrom_liftParty_dealerInList dealer codec κ C hd .flushShare _ rfl (fun _ _ => rfl) ps stN

private theorem runFrom_liftParty_pollComplainAllProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (pollComplainAllProg (F := F) (G := G) (t := t) i ps)) stN =
      pure (if ∀ j ∈ ps,
            i ∈ (stN.complainBcast j).delivered ∧ (stN.complainBcast j).outcome.isSome then
          some (fun j => if j ∈ ps then (stN.complainBcast j).outcome.getD none else none)
        else none, stN) := by
  induction ps with
  | nil =>
    rw [pollComplainAllProg]; erw [liftParty_pure, Machine.runFrom_pure]
    simp only [List.not_mem_nil, IsEmpty.forall_iff, ↓reduceIte, implies_true]; rfl
  | cons j rest ih =>
    dsimp only [pollComplainAllProg]
    erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
      runFrom_queryParty dealer codec κ C hi, pure_bind, liftParty_bind, Machine.runFrom_bind, ih,
      pure_bind]
    dsimp only [VSSNetState.onInput, BroadcastState.onInput]
    by_cases hij : i ∈ (stN.complainBcast j).delivered
    · cases hoj : (stN.complainBcast j).outcome with
      | none =>
        simp only [hij, ↓reduceIte, Option.map_none]
        erw [liftParty_pure, Machine.runFrom_pure]
        have hfall : ¬ ∀ k ∈ j :: rest,
            i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
          fun h => by have := (h j (List.mem_cons_self ..)).2; simp [hoj] at this
        simp only [hfall, ↓reduceIte]; rfl
      | some b? =>
        simp only [hij, ↓reduceIte, Option.map_some]
        by_cases hrest : ∀ k ∈ rest,
            i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome
        · have hfall : ∀ k ∈ j :: rest,
              i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
            fun k hk => (List.mem_cons.mp hk).elim
              (fun he => ⟨he ▸ hij, by simp [he, hoj]⟩) (hrest k)
          have hfn : Function.update (fun k => if k ∈ rest then
              (stN.complainBcast k).outcome.getD none else none) j b? =
              fun k => if k ∈ j :: rest then
                (stN.complainBcast k).outcome.getD none else none := by
            ext k; rcases eq_or_ne k j with rfl | hkj
            · simp [hoj]
            · simp [hkj]
          split_ifs
          dsimp only
          erw [liftParty_pure, Machine.runFrom_pure, hfn]; rfl
        · have hfall : ¬ ∀ k ∈ j :: rest,
              i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
            fun h => hrest fun k hk => h k (List.mem_cons_of_mem j hk)
          split_ifs
          dsimp only
          erw [liftParty_pure, Machine.runFrom_pure]; rfl
    · simp only [hij, ↓reduceIte]
      erw [liftParty_pure, Machine.runFrom_pure]
      have hfall : ¬ ∀ k ∈ j :: rest,
          i ∈ (stN.complainBcast k).delivered ∧ (stN.complainBcast k).outcome.isSome :=
        fun h => hij (h j (List.mem_cons_self ..)).1
      simp only [hfall, ↓reduceIte]; rfl

private theorem runFrom_liftParty_pollOpenSharesProg {n : ℕ} {F G : Type} {t : ℕ} (dealer : Fin n)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C)
    (ps : List (Fin n)) (stN : VSSNetState n F G t) :
    (corruptRouter C ((fvssNet n dealer F G t codec).toProtocol κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ n (VSSSubIn n F G t) (VSSNetBackQ n F G t))
          (NetR := RoutedNetR (VSSSubOut n F G t) (VSSNetBackR n F G t))
          (pollOpenSharesProg (F := F) (G := G) (t := t) i ps)) stN =
      pure (fun j => if j ∈ ps ∧ i ∈ (stN.openBcast j).delivered then
        (stN.openBcast j).outcome.getD none else none, stN) := by
  induction ps with
  | nil =>
    rw [pollOpenSharesProg]; erw [liftParty_pure, Machine.runFrom_pure]
    simp only [List.not_mem_nil, false_and, ↓reduceIte]; rfl
  | cons j rest ih =>
    dsimp only [pollOpenSharesProg]
    erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
      runFrom_queryParty dealer codec κ C hi, pure_bind, liftParty_bind, Machine.runFrom_bind, ih,
      pure_bind]
    dsimp only [VSSNetState.onInput, BroadcastState.onInput]
    by_cases hik : i ∈ (stN.openBcast j).delivered
    · simp only [hik, ↓reduceIte]
      rcases hoj : (stN.openBcast j).outcome with _ | (_ | x) <;>
        · erw [liftParty_pure, Machine.runFrom_pure]
          congr 2; ext k
          rcases eq_or_ne k j with rfl | hkj
          · simp [hik, hoj]
          · simp only [Function.update_of_ne hkj]
            split_ifs <;> simp_all [List.mem_cons]
    · simp only [hik, ↓reduceIte]
      erw [liftParty_pure, Machine.runFrom_pure]
      congr 2; ext k
      rcases eq_or_ne k j with rfl | hkj
      · simp [hik]
      · simp only [Function.update_of_ne hkj]
        split_ifs <;> simp_all [List.mem_cons]

private theorem closeEval_real_hybridNet {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (q : VSSHybridNetQ n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold)
    (r : VSSHybridNetR) (st' : VSSHybridState n F G params × VSSNetState n F G params.threshold)
    (h : (corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)).runFrom
      (liftParty (((vssHybrid n dealer F G params g codec κ C).handle (.inr q)).run stH)) stN =
      pure ((r, st'.1), st'.2)) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl q)))).run (stH, stN)) = PMF.pure (.inr (.inl r), st') := by
  erw [closeEval_corruptRouter_inr_inr]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)).runFrom
      (liftParty ((Sum.inl <$>
        (vssHybrid n dealer F G params g codec κ C).handle (.inr q)).run stH)) stN)) = _
  erw [StateT.run_map, liftParty_map, Machine.runFrom_map, h, map_pure,
    Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Closed evaluation of `corruptRouter C (vssProtocol ...)` on party inputs. -/
theorem closeEval_real_party {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inl (i, x))).run (stH, stN)) =
      if i ∈ C then PMF.pure (none, (stH, stN))
      else PMF.pure (match x with
        | .deal s =>
          if i = dealer && stH.dealerInput.isNone && !stH.dealerSent then
            (none, ({ stH with dealerInput := some s }, stN))
          else (none, (stH, stN))
        | .openReq =>
          if stH.dealOut i = some true then
            (none, ({ stH with openReq := Function.update stH.openReq i true }, stN))
          else (none, (stH, stN))
        | .poll => (stH.partyView i, (stH, stN))) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; erw [corruptRouter_handle_inl_of_mem C _ hi]
    exact Machine.closeEval_pure _
  · simp only [hi, ↓reduceIte]; erw [corruptRouter_handle_inl_of_notMem C _ hi]
    change Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)).runFrom
        (liftParty (((vssHybrid n dealer F G params g codec κ C).handle (.inl (i, x))).run stH))
        stN) = _
    dsimp only [vssHybrid, StateT.run]; simp only [hi, ↓reduceIte]
    cases x with
    | deal _ =>
      split_ifs <;>
        (erw [liftParty_pure, Machine.runFrom_pure, map_pure, Machine.closeEval_pure]; rfl)
    | openReq =>
      split_ifs <;>
        (erw [liftParty_pure, Machine.runFrom_pure, map_pure, Machine.closeEval_pure]; rfl)
    | poll => erw [liftParty_pure, Machine.runFrom_pure, map_pure, Machine.closeEval_pure]; rfl

/-- Closed evaluation of `corruptRouter C (vssProtocol ...)` on adversary-routed party queries. -/
theorem closeEval_real_routed_party {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : VSSInput F)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inl (i, x)))).run (stH, stN)) = PMF.pure (.inl none, (stH, stN)) := by
  by_cases hi : i ∈ C
  · erw [closeEval_corruptRouter_inr_inl_mem C _ hi]
    change (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)).runFrom
        (liftParty (if i ∈ C then pure (none, stH) else _)) stN)).map _ = _
    simp only [hi, ↓reduceIte]
    erw [liftParty_pure, Machine.runFrom_pure, map_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  · exact closeEval_corruptRouter_inr_inl_notMem C _ hi _ _

/-- Closed evaluation of `stepDealer`. -/
theorem closeEval_real_stepDealer {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl .stepDealer)))).run (stH, stN)) =
      if dealer ∈ C then PMF.pure (.inr (.inl .ack), (stH, stN))
      else if stH.dealerSent then
        PMF.pure (.inr (.inl .ack), (stH, flushSharesNet dealer codec (List.finRange n) stN))
      else match stH.dealerInput with
        | none => PMF.pure (.inr (.inl .ack), (stH, stN))
        | some s =>
          (ProbComp.uniform (Shamir.Randomness params)).eval.map fun r =>
            (.inr (.inl .ack), stepDealerWithRand dealer params g codec r s stH stN) := by
  by_cases hd : dealer ∈ C
  · simp only [hd, ↓reduceIte]
    refine closeEval_real_hybridNet dealer params g codec κ C .stepDealer stH stN .ack (stH, stN) ?_
    dsimp only [vssHybrid, StateT.run, handleStepDealer]; simp only [hd, ↓reduceIte]
    erw [liftParty_pure, Machine.runFrom_pure]; rfl
  · simp only [hd, ↓reduceIte]
    by_cases hsent : stH.dealerSent
    · simp only [hsent, ↓reduceIte]
      refine closeEval_real_hybridNet dealer params g codec κ C .stepDealer stH stN .ack _ ?_
      dsimp only [vssHybrid, StateT.run, handleStepDealer]; simp only [hd, hsent, ↓reduceIte]
      erw [liftParty_bind, Machine.runFrom_bind, runFrom_liftParty_flushSharesProg dealer codec κ C
        hd, pure_bind, liftParty_pure, Machine.runFrom_pure]; rfl
    · simp only [hsent, Bool.false_eq_true, ↓reduceIte]
      cases hinp : stH.dealerInput with
      | none =>
        refine closeEval_real_hybridNet dealer params g codec κ C .stepDealer stH stN .ack _ ?_
        dsimp only [vssHybrid, StateT.run, handleStepDealer]
        simp only [hd, hsent, hinp, ↓reduceIte]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
      | some s =>
        dsimp only
        erw [closeEval_corruptRouter_inr_inr]
        change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
          (corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)).runFrom
            (liftParty ((Sum.inl <$>
              (vssHybrid n dealer F G params g codec κ C).handle (.inr .stepDealer)).run stH))
            stN)) = _
        erw [StateT.run_map, liftParty_map, Machine.runFrom_map, Machine.closeEval_map,
          Machine.closeEval_map]
        dsimp only [vssHybrid, handleStepDealer, StateT.run]
        simp only [hd, hsent, hinp, ↓reduceIte]
        erw [liftParty_bind, liftParty_sample, Machine.runFrom_bind, Machine.runFrom_sample,
          Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
          PMF.map_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        dsimp only [Function.comp_def]
        erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
          runFrom_queryParty dealer codec κ C hd, pure_bind, liftParty_bind, liftParty_pure,
          Machine.runFrom_bind, runFrom_liftParty_sendSharesProg dealer codec κ C hd, pure_bind,
          Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_bind, PMF.pure_map,
          Equiv.prodAssoc_apply]
        dsimp only [Prod.map, id_eq, stepDealerWithRand]
        rw [hinp]
        rfl

/-- Closed evaluation of `stepPartyCheck i`. -/
theorem closeEval_real_stepPartyCheck {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepPartyCheck i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepPartyCheckPure dealer params g codec i stH stN) := by
  refine closeEval_real_hybridNet dealer params g codec κ C (.stepPartyCheck i) stH stN .ack _ ?_
  dsimp only [vssHybrid, StateT.run, stepPartyCheckPure]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
  · by_cases hchk : stH.checked i
    · simp only [hi, hchk, ↓reduceIte]
      erw [liftParty_pure, Machine.runFrom_pure]; rfl
    · simp only [hi, hchk, Bool.false_eq_true, ↓reduceIte]
      erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
        runFrom_queryParty dealer codec κ C hi, pure_bind, liftParty_bind, liftParty_query,
        Machine.runFrom_bind, runFrom_queryParty dealer codec κ C hi, pure_bind]
      dsimp only [partyCheckStep]
      rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
        _ | ⟨⟨_ | ⟨C_vec⟩⟩ | _ | _ | _ | _⟩ <;>
        try (erw [liftParty_pure, Machine.runFrom_pure]; rfl)
      rcases hrs : ((stN.onInput dealer codec i .pollCommit).2.onInput dealer codec i
          .recvShare).1 with _ | ⟨_ | w | _ | _ | _⟩ <;>
        try (erw [liftParty_pure, Machine.runFrom_pure]; rfl)
      dsimp only
      cases codec.dec w with
      | none =>
        erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
          runFrom_queryParty dealer codec κ C hi, pure_bind, liftParty_pure, Machine.runFrom_pure]
        rfl
      | some σ =>
        dsimp only
        split_ifs <;>
          (erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
            runFrom_queryParty dealer codec κ C hi, pure_bind, liftParty_pure,
            Machine.runFrom_pure]; rfl)

/-- Closed evaluation of `stepDealerResolve`. -/
theorem closeEval_real_stepDealerResolve {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl .stepDealerResolve)))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if dealer ∈ C then (stH, stN) else stepDealerResolvePure dealer params codec stH stN) := by
  refine closeEval_real_hybridNet dealer params g codec κ C .stepDealerResolve stH stN .ack _ ?_
  dsimp only [vssHybrid, StateT.run, stepDealerResolvePure]
  by_cases hd : dealer ∈ C
  · simp only [hd, ↓reduceIte]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
  · by_cases hres : stH.dealerResolved
    · simp only [hd, hres, ↓reduceIte]
      erw [liftParty_pure, Machine.runFrom_pure]; rfl
    · simp only [hd, hres, Bool.false_eq_true, ↓reduceIte]
      cases stH.dealerInput <;> cases stH.dealerRand <;>
        try (erw [liftParty_pure, Machine.runFrom_pure]; rfl)
      erw [liftParty_bind, Machine.runFrom_bind,
        runFrom_liftParty_pollComplainAllProg dealer codec κ C hd, pure_bind]
      have hpc : (if ∀ j ∈ List.finRange n,
            dealer ∈ (stN.complainBcast j).delivered ∧ (stN.complainBcast j).outcome.isSome
          then some (fun j => if j ∈ List.finRange n then
            (stN.complainBcast j).outcome.getD none else none)
          else none) = pollComplainMap dealer stN := by simp [pollComplainMap]
      rw [hpc]
      cases pollComplainMap dealer stN with
      | none => erw [liftParty_pure, Machine.runFrom_pure]; rfl
      | some compl =>
        dsimp only
        split_ifs
        · erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
            runFrom_queryParty dealer codec κ C hd, pure_bind, liftParty_pure,
            Machine.runFrom_pure]; rfl
        · erw [liftParty_pure, Machine.runFrom_pure]; rfl

/-- Closed evaluation of `stepFinishDeal i`. -/
theorem closeEval_real_stepFinishDeal {n : ℕ} {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (dealer : Fin n)
    (params : Shamir.Params F (Fin n)) (g : G) (codec : ShareCodec F) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (stH : VSSHybridState n F G params)
    (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepFinishDeal i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepFinishDealPure dealer params g codec i stH stN) := by
  refine closeEval_real_hybridNet dealer params g codec κ C (.stepFinishDeal i) stH stN .ack _ ?_
  dsimp only [vssHybrid, StateT.run, handleStepFinishDeal, stepFinishDealPure]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
  · by_cases hdone : (stH.dealOut i).isSome
    · simp only [hi, hdone, ↓reduceIte]
      erw [liftParty_pure, Machine.runFrom_pure]; rfl
    · simp only [hi, hdone, Bool.false_eq_true, ↓reduceIte]
      erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
        runFrom_queryParty dealer codec κ C hi, pure_bind]
      rcases hrc : (stN.onInput dealer codec i .pollCommit).1 with
        _ | ⟨⟨_ | ⟨C_vec⟩⟩ | _ | _ | _ | _⟩ <;>
        try (erw [liftParty_pure, Machine.runFrom_pure]; rfl)
      erw [liftParty_bind, Machine.runFrom_bind,
        runFrom_liftParty_pollComplainAllProg dealer codec κ C hi, pure_bind]
      have hpc : (if ∀ j ∈ List.finRange n,
            i ∈ ((stN.onInput dealer codec i .pollCommit).2.complainBcast j).delivered ∧
              ((stN.onInput dealer codec i .pollCommit).2.complainBcast j).outcome.isSome
          then some (fun j => if j ∈ List.finRange n then
            ((stN.onInput dealer codec i .pollCommit).2.complainBcast j).outcome.getD none
            else none)
          else none) = pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 := by
        simp [pollComplainMap]
      rw [hpc]
      cases pollComplainMap i (stN.onInput dealer codec i .pollCommit).2 with
      | none => erw [liftParty_pure, Machine.runFrom_pure]; rfl
      | some compl =>
        dsimp only
        split_ifs
        · erw [liftParty_pure, Machine.runFrom_pure]; rfl
        · erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
            runFrom_queryParty dealer codec κ C hi, pure_bind, liftParty_pure,
            Machine.runFrom_pure]; rfl

/-- Closed evaluation of `stepOpen i`. -/
theorem closeEval_real_stepOpen {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepOpen i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepOpenPure dealer params codec i stH stN) := by
  refine closeEval_real_hybridNet dealer params g codec κ C (.stepOpen i) stH stN .ack _ ?_
  dsimp only [vssHybrid, StateT.run, stepOpenPure]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
  · simp only [hi, decide_false, Bool.false_or, ↓reduceIte]
    by_cases hskip : !stH.openReq i || stH.openSent i
    · simp only [hskip, ↓reduceIte]
      erw [liftParty_pure, Machine.runFrom_pure]; rfl
    · simp only [hskip]
      by_cases hdeal : stH.dealOut i = some true
      · simp only [hdeal, ↓reduceIte]
        cases stH.partyShare i with
        | none => erw [liftParty_pure, Machine.runFrom_pure]; rfl
        | some σ =>
          erw [liftParty_bind, liftParty_query, Machine.runFrom_bind,
            runFrom_queryParty dealer codec κ C hi, pure_bind, liftParty_pure,
            Machine.runFrom_pure]
          rfl
      · simp only [hdeal, ↓reduceIte]
        erw [liftParty_pure, Machine.runFrom_pure]; rfl

/-- Closed evaluation of `stepFinishOpen i`. -/
theorem closeEval_real_stepFinishOpen {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inl (.stepFinishOpen i))))).run (stH, stN)) =
      PMF.pure (.inr (.inl .ack),
        if i ∈ C then (stH, stN) else stepFinishOpenPure params g i stH stN) := by
  refine closeEval_real_hybridNet dealer params g codec κ C (.stepFinishOpen i) stH stN .ack _ ?_
  dsimp only [vssHybrid, StateT.run, stepFinishOpenPure]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
  · simp only [hi, decide_false, Bool.false_or, ↓reduceIte]
    by_cases hskip : !stH.openReq i || (stH.openOut i).isSome
    · simp only [hskip, ↓reduceIte]
      erw [liftParty_pure, Machine.runFrom_pure]; rfl
    · simp only [hskip]
      cases stH.dealOut i <;> try (erw [liftParty_pure, Machine.runFrom_pure]; rfl)
      case some b =>
        cases b <;> try (erw [liftParty_pure, Machine.runFrom_pure]; rfl)
        cases stH.dealCommit i <;> try (erw [liftParty_pure, Machine.runFrom_pure]; rfl)
        case some C_vec =>
          erw [liftParty_bind, Machine.runFrom_bind,
            runFrom_liftParty_pollOpenSharesProg dealer codec κ C hi, pure_bind]
          have hpo : (fun j => if j ∈ List.finRange n ∧ i ∈ (stN.openBcast j).delivered then
              (stN.openBcast j).outcome.getD none else none) = pollOpenMap i stN := by
            ext j; simp [pollOpenMap]
          rw [hpo]
          cases hrec : reconstructFromOpens params g C_vec (pollOpenMap i stN) with
          | none => simp only [hrec]; erw [liftParty_pure, Machine.runFrom_pure]; rfl
          | some v => simp only [hrec]; erw [liftParty_pure, Machine.runFrom_pure]; rfl

/-- Closed evaluation of a direct `fvssNet` routed-network query. -/
theorem closeEval_real_subNet {n : ℕ} {F G : Type} [Field F] [Fintype F] [AddCommGroup G]
    [Module F G] [DecidableEq G] (dealer : Fin n) (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (VSSSubIn n F G params.threshold) (VSSNetBackQ n F G params.threshold))
    (stH : VSSHybridState n F G params) (stN : VSSNetState n F G params.threshold) :
    Machine.closeEval (((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).handle
      (.inr (.inr (.inr subQ)))).run (stH, stN)) =
      PMF.pure (.inr (.inr (stN.stepRouted dealer codec C subQ).1),
        (stH, (stN.stepRouted dealer codec C subQ).2)) := by
  set P := corruptRouter C ((fvssNet n dealer F G params.threshold codec).toProtocol κ C)
  have hq : P.runFrom (queryAdv subQ) stN = pure (stN.stepRouted dealer codec C subQ) := by
    erw [Machine.runFrom_query]
    rcases subQ with ⟨i, sx⟩ | bq
    · by_cases hi : i ∈ C
      · erw [corruptRouter_handle_inr_inl_of_mem C _ hi]
        simp only [fvssNet, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
          VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte]; rfl
      · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
        simp only [VSSNetState.stepRouted, routedPure_inl, hi, ↓reduceIte]; rfl
    · erw [corruptRouter_handle_inr_inr]
      simp only [fvssNet, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        VSSNetState.stepRouted, routedPure_inr]; rfl
  erw [closeEval_corruptRouter_inr_inr]
  change (Machine.closeEval (Equiv.prodAssoc _ _ _ <$> P.runFrom
    ((StateT.lift (Sum.inr <$> queryAdv subQ)).run stH) stN)).map _ = _
  erw [StateT.run_lift, bind_pure_comp, Functor.map_map, Machine.runFrom_map, hq, map_pure,
    Machine.closeEval_pure, PMF.pure_map]; rfl

end Cslib.Crypto.Protocols.UC.UCVSS

