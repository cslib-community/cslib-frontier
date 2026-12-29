/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.WordPorts
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Encoded-Length Bounds, Sum Dispatch, and Reserve Codecs for `PAKE-to-aPAKE`

Shared library infrastructure (no cited result) supporting the strict-PPT certificates and
reachable reply-cap proofs for `PAKE-to-aPAKE` over the binary word ports of `WordPorts.lean`:

* Exact `assocWeightSum` balance laws on `upsertAssoc` hits and misses, clamping/map length bounds,
  and encoded-length bounds for the shared records, metadata snapshots, queries, and composed
  `pakeToApakeLocalNetPort` words.
* Polynomial-time reply constructors for `PAKEBackR` and `PAKEtoAPAKENetR`, plus direct sum-second
  dispatch rules for `ComputableInPolyTime`, `IsPPTOn`, and `IsOraclePPTOn`.
* Unary-reserve state encoding `encWithReserve`, total decoder `decWithReserve`, handler-branch
  lift `ofReserve_branch`, and closed-protocol certificate builder `protocol_isPPT_of_reserve`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeInputSize`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.outerNetQSize`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBackQSize`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeBackQSize`: raw payload-length measures bounded by
  the corresponding encoded query lengths.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encParamState`: paired `(PPTParam n, S)` encoding.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.encWithReserve`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.decWithReserve`: state encoding and total decoder
  prepending a framed unary reserve potential to pay for one-shot copies of stored entries.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.assocWeightSum_upsertAssoc_of_some`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.assocWeightSum_upsertAssoc_of_none`: exact `assocWeightSum`
  balance laws on `upsertAssoc` hits and misses.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeInputSize_le_query`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.outerNetQSize_le_query`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeBackQSize_le_query`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.apakeBackQSize_le_query`: query-length lower bounds.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ofReserve_branch`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.protocol_isPPT_of_reserve`: strict-PPT lifting helpers for
  unary-reserve state codecs.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: context for UC
  polynomial time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (upsertAssoc assocWeightSum)

/-! ### 1. List, clamping, and `assocWeightSum` helpers -/

/-- Clamping never increases a word's length. -/
theorem length_clampWord_le_self (bound : ℕ) (w : List Bool) :
    (clampWord bound w).length ≤ w.length := by
  unfold clampWord
  split_ifs <;> simp

/-- Exact `assocWeightSum` balance when `upsertAssoc` overwrites the first entry matching `k`. -/
theorem assocWeightSum_upsertAssoc_of_some {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    (w : K → V → ℕ) {xs : List (K × V)} {k : K} {v : V} (v' : V)
    (h : xs.lookup k = some v) :
    assocWeightSum w (upsertAssoc k v' xs) + w k v = assocWeightSum w xs + w k v' := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', u⟩
    by_cases hk : k' = k
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp only [assocWeightSum, upsertAssoc, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · simp only [List.lookup_cons, beq_false_of_ne (Ne.symm hk)] at h
      have hrec := ih h
      simp only [assocWeightSum, upsertAssoc, hk, ↓reduceIte, List.map_cons,
        List.sum_cons] at hrec ⊢
      omega

/-- Exact `assocWeightSum` when `upsertAssoc` appends a missing key `k`. -/
theorem assocWeightSum_upsertAssoc_of_none {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    (w : K → V → ℕ) {xs : List (K × V)} {k : K} (v' : V) (h : xs.lookup k = none) :
    assocWeightSum w (upsertAssoc k v' xs) = assocWeightSum w xs + w k v' := by
  have hnm : k ∉ xs.map Prod.fst := by
    intro hm
    obtain ⟨⟨k', u⟩, hmem, rfl⟩ := List.mem_map.mp hm
    simpa using List.lookup_eq_none_iff.mp h (k', u) hmem
  rw [Cslib.ForMathlib.List.upsertAssoc_eq_append_of_notMem k v' xs hnm]
  simp only [assocWeightSum, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero]

/-! ### 2. Record, snapshot, and port encoded-length bounds -/

/-- `encPAKEStatus` uses at most `2` bits. -/
theorem length_encPAKEStatus_le (st : PAKEStatus) : (encPAKEStatus st).length ≤ 2 := by
  cases st <;> simp [encPAKEStatus, pakeStatusEquiv]

/-- `encParty2` uses at most `1` bit. -/
theorem length_encParty2_le (p : Fin 2) : (encParty2 p).length ≤ 1 := by
  fin_cases p <;> simp [encParty2, encFinEnum_fin_apply]

/-- `encPAKEPartyView` uses at most `6` bits. -/
theorem length_encPAKEPartyView_le (v : PAKEPartyView) : (encPAKEPartyView v).length ≤ 6 := by
  have h := length_encPAKEStatus_le v.status
  change (encProd encPAKEStatus encBool (v.status, v.completed)).length ≤ 6
  enc_len

/-- `encPAKESessionKey` has length at most `k.sid.raw.length + 3`. -/
theorem length_encPAKESessionKey_le (k : PAKESessionKey) :
    (encPAKESessionKey k).length ≤ k.sid.raw.length + 3 := by
  have h := length_encParty2_le k.party
  have hs : (encPAKESessionId k.sid).length = k.sid.raw.length := rfl
  change (encProd encParty2 encPAKESessionId (k.party, k.sid)).length ≤ k.sid.raw.length + 3
  enc_len

/-- `encAPAKESessionView` has length at most `2 * v.uid.raw.length + 7`. -/
theorem length_encAPAKESessionView_le (v : APAKESessionView) :
    (encAPAKESessionView v).length ≤ 2 * v.uid.raw.length + 7 := by
  have h := length_encPAKEStatus_le v.status
  have hu : (encAPAKEUserId v.uid).length = v.uid.raw.length := rfl
  change (encProd encAPAKEUserId (encProd encPAKEStatus encBool)
    (v.uid, v.status, v.completed)).length ≤ 2 * v.uid.raw.length + 7
  enc_len

/-- Exact encoded length of `PAKEKeyBundle`. -/
theorem length_encPAKEKeyBundle (b : PAKEKeyBundle) :
    (encPAKEKeyBundle b).length = 2 * b.key.length + 2 * b.kcS.length + b.kcC.length + 2 := by
  change (encProd encBits (encProd encBits encBits) (b.key, b.kcS, b.kcC)).length = _
  enc_len

/-- Exact encoded length of `PAKEtoAPAKEHashQuery`. -/
theorem length_encPAKEtoAPAKEHashQuery (q : PAKEtoAPAKEHashQuery) :
    (encPAKEtoAPAKEHashQuery q).length =
      2 * q.uid.raw.length + 2 * q.salt.length + q.pw.length + 2 := by
  have hu : (encAPAKEUserId q.uid).length = q.uid.raw.length := rfl
  change (encProd encAPAKEUserId (encProd encBits encBits) (q.uid, q.salt, q.pw)).length = _
  enc_len

/-- Exact encoded length of `APAKEPendingReg`. -/
theorem length_encAPAKEPendingReg (r : APAKEPendingReg) :
    (encAPAKEPendingReg r).length = 2 * r.password.length + 2 := by
  change (encProd encBits encBool (r.password, r.delivered)).length = _
  enc_len

/-- Upper bound on `encAPAKEOutputBits` when any `.key k` has length at most `B`. -/
theorem length_encAPAKEOutputBits_le {o : APAKEOutput (List Bool)} {B : ℕ}
    (h : ∀ k, o = .key k → k.length ≤ B) : (encAPAKEOutputBits o).length ≤ B + 1 := by
  cases o with
  | abort => simp [encAPAKEOutputBits, apakeOutputBitsEquiv, encOptBits]
  | key k =>
    have hk := h k rfl
    change (encSilentOption encBits (some k)).length ≤ B + 1
    enc_len

/-- Linear bound on `encAPAKEUserFlags` in terms of user-identifier lengths. -/
theorem length_encAPAKEUserFlags_le (xs : List (APAKEUserId × Bool)) :
    (encAPAKEUserFlags xs).length ≤ 5 * assocWeightSum (fun u _ => u.raw.length + 1) xs := by
  induction xs with
  | nil => simp [encAPAKEUserFlags, assocWeightSum]
  | cons hd tl ih =>
    rcases hd with ⟨u, b⟩
    have hu : (encAPAKEUserId u).length = u.raw.length := rfl
    have he : (encProd encAPAKEUserId encBool (u, b)).length = 2 * u.raw.length + 2 := by enc_len
    simp only [encAPAKEUserFlags, length_encList, assocWeightSum, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- Linear bound on `encPAKESessionViews` in terms of session-identifier lengths. -/
theorem length_encPAKESessionViews_le (xs : List (PAKESessionKey × PAKEPartyView)) :
    (encPAKESessionViews xs).length ≤
      27 * assocWeightSum (fun k _ => k.sid.raw.length + 1) xs := by
  induction xs with
  | nil => simp [encPAKESessionViews, assocWeightSum]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk := length_encPAKESessionKey_le k
    have hv := length_encPAKEPartyView_le v
    have he : (encProd encPAKESessionKey encPAKEPartyView (k, v)).length ≤
        2 * k.sid.raw.length + 13 := by enc_len
    simp only [encPAKESessionViews, length_encList, assocWeightSum, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- Linear bound on `encAPAKESessionViews` in terms of session- and user-identifier lengths. -/
theorem length_encAPAKESessionViews_le (xs : List (PAKESessionKey × APAKESessionView)) :
    (encAPAKESessionViews xs).length ≤
      29 * assocWeightSum (fun k v => k.sid.raw.length + v.uid.raw.length + 1) xs := by
  induction xs with
  | nil => simp [encAPAKESessionViews, assocWeightSum]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk := length_encPAKESessionKey_le k
    have hv := length_encAPAKESessionView_le v
    have he : (encProd encPAKESessionKey encAPAKESessionView (k, v)).length ≤
        2 * k.sid.raw.length + 2 * v.uid.raw.length + 14 := by enc_len
    simp only [encAPAKESessionViews, length_encList, assocWeightSum, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- Exact encoded length of an outer query on `pakeToApakeLocalNetPort`. -/
theorem length_localNet_query_outer (q : PAKEtoAPAKENetQ) :
    (pakeToApakeLocalNetPort.query (.outer q)).length =
      (pakeToApakeOuterNetPort.query q).length + 1 := rfl

/-- A subroutine query's encoded length is at most its composed `pakeToApakeLocalNetPort` length. -/
theorem length_localNet_query_sub_ge (j : Fin 2)
    (q : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j)) :
    ((pakeToApakeSubNetPort j).query q).length ≤
      (pakeToApakeLocalNetPort.query (.sub j q)).length := by
  change _ ≤ (true :: encProd (encFinite (Fin 2)) encBits
    (j, (pakeToApakeSubNetPort j).query q)).length
  enc_len

/-- Exact encoded length of an outer reply on `pakeToApakeLocalNetPort`. -/
theorem length_localNet_reply_outer (r : PAKEtoAPAKENetR) :
    (pakeToApakeLocalNetPort.reply (.inl r)).length =
      (pakeToApakeOuterNetPort.reply r).length + 1 := rfl

/-- A subroutine reply on `pakeToApakeLocalNetPort` adds at most `4` framing bits. -/
theorem length_localNet_reply_sub_le (j : Fin 2)
    (r : RoutedNetR (pakeToApakeSubOut j) (pakeToApakeSubBackR j)) :
    (pakeToApakeLocalNetPort.reply (.inr ⟨j, r⟩)).length ≤
      ((pakeToApakeSubNetPort j).reply r).length + 4 := by
  have hj : (encFinite (Fin 2) j).length < 2 := by
    simpa [Nat.card_fin] using length_encFinite_lt j
  change (true :: encProd (encFinite (Fin 2)) encBits
    (j, (pakeToApakeSubNetPort j).reply r)).length ≤ _
  enc_len

/-- Sum of raw bitstring field lengths of an `APAKEInput`. -/
@[expose] def apakeInputSize : APAKEInput → ℕ
  | .storePwdFile u pw | .register u pw => u.raw.length + pw.length
  | .compromiseFile u => u.raw.length
  | .serverSession s u => s.raw.length + u.raw.length
  | .clientSession s u pw => s.raw.length + u.raw.length + pw.length
  | .poll s => s.raw.length

/-- `apakeInputSize x` is at most the encoded query length on `apakeIOPort`. -/
theorem apakeInputSize_le_query (x : APAKEInput) :
    apakeInputSize x ≤ (apakeIOPort.query x).length := by
  cases x <;>
    simp [apakeInputSize, apakeIOPort, WordPort.ofDecoder, apakeInputEquiv,
      encAPAKEUserId, apakeUserIdEquiv, encPAKESessionId, pakeSessionIdEquiv] <;>
    omega

/-- `apakeInputSize x` is at most the encoded party query length on `apakePartyPort`. -/
theorem apakeInputSize_le_partyQuery (i : Fin 2) (x : APAKEInput) :
    apakeInputSize x ≤ (apakePartyPort.query (i, x)).length := by
  have h := apakeInputSize_le_query x
  change _ ≤ (encProd encParty2 apakeIOPort.query (i, x)).length
  enc_len

/-- Sum of raw bitstring field lengths of a `PAKEtoAPAKENetQ`. -/
@[expose] def outerNetQSize : PAKEtoAPAKENetQ → ℕ
  | .deliverRegister u | .readPwdFile u => u.raw.length
  | .readServerSalt s | .readServerConfirm s | .readClientConfirm s => s.raw.length
  | .deliverSalt s w | .deliverServerConfirm s w | .deliverClientConfirm s w =>
      s.raw.length + w.length

/-- `outerNetQSize q` is at most the encoded query length on `pakeToApakeOuterNetPort`. -/
theorem outerNetQSize_le_query (q : PAKEtoAPAKENetQ) :
    outerNetQSize q ≤ (pakeToApakeOuterNetPort.query q).length := by
  cases q <;>
    simp [outerNetQSize, pakeToApakeOuterNetPort, WordPort.ofEquiv, WordPort.ofDecoder,
      pakeToApakeNetQEquiv, encAPAKEUserId, apakeUserIdEquiv, encPAKESessionId,
      pakeSessionIdEquiv] <;>
    omega

/-- Sum of raw payload lengths of a `PAKEBackQ PAKEKeyBundle`. -/
@[expose] def pakeBackQSize : PAKEBackQ PAKEKeyBundle → ℕ
  | .listSessions => 0
  | .readSession s _ => s.raw.length
  | .testPwd s _ pw => s.raw.length + pw.length
  | .newKey s _ k? => s.raw.length + (k?.map fun b => (encPAKEKeyBundle b).length).getD 0

/-- `pakeBackQSize q` is at most the encoded query length on `pakeBundleBackPort`. -/
theorem pakeBackQSize_le_query (q : PAKEBackQ PAKEKeyBundle) :
    pakeBackQSize q ≤ (pakeBundleBackPort.query q).length := by
  cases q with
  | listSessions => exact Nat.zero_le _
  | readSession _ _ | testPwd _ _ _ =>
    simp [pakeBackQSize, pakeBundleBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
      pakeBackQBundleEquiv, encPAKESessionId, pakeSessionIdEquiv]
    omega
  | newKey s p k? =>
    cases k? <;>
      simp [pakeBackQSize, pakeBundleBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
        pakeBackQBundleEquiv, encPAKESessionId, pakeSessionIdEquiv] <;>
      omega

/-- Sum of raw payload lengths of an `APAKEBackQ (List Bool)` needed by growth bounds. -/
@[expose] def apakeBackQSize : APAKEBackQ (List Bool) → ℕ
  | .deliverRegister u => u.raw.length
  | _ => 0

/-- `apakeBackQSize q` is at most the encoded query length on `apakeBackPort`. -/
theorem apakeBackQSize_le_query (q : APAKEBackQ (List Bool)) :
    apakeBackQSize q ≤ (apakeBackPort.query q).length := by
  cases q with
  | deliverRegister u =>
    simp [apakeBackQSize, apakeBackPort, WordPort.ofEquiv, WordPort.ofDecoder,
      apakeBackQBitsEquiv, encAPAKEUserId, apakeUserIdEquiv]
    omega
  | _ => exact Nat.zero_le _

/-! ### 3. Shared reply constructors and sum-second dispatch rules -/

private abbrev encPAKEBackRSum : PAKEBackRSum ↪ List Bool :=
  encSum encPAKESessionViews
    (encSum (encSilentOption encPAKEPartyView)
      (encSum encBool (encSilentOption encPAKEPartyView)))

private abbrev encOuterNetRSum : PAKEtoAPAKENetRSum ↪ List Bool :=
  encSum (encSilentOption (encProd encBits encBits))
    (encSum (encSilentOption (encProd encAPAKEUserId encBits))
      (encSum encOptBits encBool))

section ReplyCtors

variable {α : Type} {ea : α ↪ List Bool}

/-- Constructing `PAKEBackR.sessionList` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_sessionList
    {f : α → List (PAKESessionKey × PAKEPartyView)}
    (hf : ComputableInPolyTime f ea encPAKESessionViews) :
    ComputableInPolyTime (fun x => PAKEBackR.sessionList (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inl (f x) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEBackR.sessionView` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_sessionView {f : α → Option PAKEPartyView}
    (hf : ComputableInPolyTime f ea (encSilentOption encPAKEPartyView)) :
    ComputableInPolyTime (fun x => PAKEBackR.sessionView (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inl (f x)) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEBackR.testResult` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_testResult {f : α → Bool}
    (hf : ComputableInPolyTime f ea encBool) :
    ComputableInPolyTime (fun x => PAKEBackR.testResult (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inl (f x))) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEBackR.keyDelivered` is polynomial-time. -/
@[fun_prop] theorem computable_pakeBackR_keyDelivered {f : α → Option PAKEPartyView}
    (hf : ComputableInPolyTime f ea (encSilentOption encPAKEPartyView)) :
    ComputableInPolyTime (fun x => PAKEBackR.keyDelivered (f x)) ea pakeBundleBackPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inr (f x))) : PAKEBackRSum))
    ea encPAKEBackRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.pwdFile` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_pwdFile {f : α → Option (List Bool × List Bool)}
    (hf : ComputableInPolyTime f ea (encSilentOption (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.pwdFile (f x))
      ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inl (f x) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.serverSalt` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_serverSalt {f : α → Option (APAKEUserId × List Bool)}
    (hf : ComputableInPolyTime f ea (encSilentOption (encProd encAPAKEUserId encBits))) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.serverSalt (f x))
      ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inl (f x)) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.confirmTag` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_confirmTag {f : α → Option (List Bool)}
    (hf : ComputableInPolyTime f ea encOptBits) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.confirmTag (f x))
      ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inl (f x))) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

/-- Constructing `PAKEtoAPAKENetR.ack` is polynomial-time. -/
@[fun_prop] theorem computable_outerNetR_ack {f : α → Bool}
    (hf : ComputableInPolyTime f ea encBool) :
    ComputableInPolyTime (fun x => PAKEtoAPAKENetR.ack (f x)) ea pakeToApakeOuterNetPort.reply :=
  (by realize_ppt : ComputableInPolyTime (fun x => (.inr (.inr (.inr (f x))) : PAKEtoAPAKENetRSum))
    ea encOuterNetRSum).of_enc_eq fun _ => rfl

end ReplyCtors

/-- Paired encoding with a sum second component, used by the sum-second dispatch rules below. -/
abbrev encProdSum {α β γ : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) (ec : γ ↪ List Bool) :
    α × (β ⊕ γ) ↪ List Bool :=
  encProd ea (encSum eb ec)

/-- Direct sum-second case split for `ComputableInPolyTime`. -/
theorem computable_sum_snd {α β γ δ : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {f : α × (β ⊕ γ) → δ}
    (hL : ComputableInPolyTime (fun p : α × β => f (p.1, .inl p.2)) (encProd ea eb) ed)
    (hR : ComputableInPolyTime (fun p : α × γ => f (p.1, .inr p.2)) (encProd ea ec) ed) :
    ComputableInPolyTime f (encProdSum ea eb ec) ed :=
  (ComputableInPolyTime.sumElimSnd
    (left := fun a b => f (a, .inl b)) (right := fun a c => f (a, .inr c)) hL hR).of_enc_eq
    fun ⟨_, s⟩ => by cases s <;> rfl

/-- Direct sum-second case split for `IsPPTOn`. -/
theorem isPPTOn_sum_snd {α β γ δ : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {f : α × (β ⊕ γ) → ProbComp δ}
    (hL : IsPPTOn (encProd ea eb) ed fun p => f (p.1, .inl p.2))
    (hR : IsPPTOn (encProd ea ec) ed fun p => f (p.1, .inr p.2)) :
    IsPPTOn (encProdSum ea eb ec) ed f :=
  (IsPPTOn.sumElimSnd hL hR).congr fun ⟨_, s⟩ => by cases s <;> rfl

/-- Direct sum-second case split for `IsOraclePPTOn`. -/
theorem isOraclePPTOn_sum_snd {Op α β γ δ : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {f : α × (β ⊕ γ) → FunctionOracleComp Op δ}
    (hL : IsOraclePPTOn (encProd ea eb) ed fun p => f (p.1, .inl p.2))
    (hR : IsOraclePPTOn (encProd ea ec) ed fun p => f (p.1, .inr p.2)) :
    IsOraclePPTOn (encProdSum ea eb ec) ed f :=
  (IsOraclePPTOn.sumElimSnd hL hR).of_eq fun ⟨_, s⟩ => by cases s <;> rfl

/-- Transport the second input of an `IsPPTOn` program along an encoding-preserving equivalence. -/
theorem isPPTOn_transport_snd {α β β' γ : Type}
    {ea : α ↪ List Bool} {eb' : β' ↪ List Bool} {eg : γ ↪ List Bool}
    (e : β ≃ β') {f : α × β → ProbComp γ}
    (hf : IsPPTOn (encProd ea eb') eg fun p => f (p.1, e.symm p.2)) :
    IsPPTOn (encProd ea (e.toEmbedding.trans eb')) eg f :=
  (hf.preprocess ((ComputableInPolyTime.fst ea _).prod
    ((ComputableInPolyTime.of_eq (f := e) fun _ => rfl).comp
      (ComputableInPolyTime.snd ea _)))).congr fun ⟨_, _⟩ => by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Transport the second input of a `ComputableInPolyTime` map along an encoding-preserving
equivalence. -/
theorem computable_transport_snd {α β β' γ : Type}
    {ea : α ↪ List Bool} {eb' : β' ↪ List Bool} {eg : γ ↪ List Bool}
    (e : β ≃ β') {f : α × β → γ}
    (hf : ComputableInPolyTime (fun p : α × β' => f (p.1, e.symm p.2)) (encProd ea eb') eg) :
    ComputableInPolyTime f (encProd ea (e.toEmbedding.trans eb')) eg :=
  (hf.comp ((ComputableInPolyTime.fst ea _).prod
    ((ComputableInPolyTime.of_eq (f := e) fun _ => rfl).comp
      (ComputableInPolyTime.snd ea _)))).of_enc_eq fun ⟨_, _⟩ => by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Support of a lowered `ProbOracleComp.sample` reduces to `ProbComp.eval` support. -/
theorem mem_support_of_lowerWith_sample {ι α : Type} {E : ι → Type}
    {I : WordInterface E} {lim : ℕ} {m : ProbComp α} {y : α}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (ProbOracleComp.sample m))) :
    y ∈ m.eval.support := by
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at h
  exact h

/-- A unary polynomial-time schedule evaluated at `p.secParam` is `PolyBounded` in
`encPPTParam n`. -/
theorem polyBounded_param_of_unary {n : ℕ} {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    PolyBounded (fun p : PPTParam n => (encPPTParam n p).length) (fun p => f p.secParam) := by
  have hsec : ComputableInPolyTime (fun p : PPTParam n => p.secParam)
      (encPPTParam n) encUnary := by realize_ppt
  simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
    (hf.comp hsec).polyBounded_length

/-! ### 4. Unary-reserve state decoder and closed-protocol certificate builder -/

/-- Paired encoding of `PPTParam n` and a machine state `S`. -/
noncomputable abbrev encParamState {S : Type} (n : ℕ) (encS : S ↪ List Bool) :
    PPTParam n × S ↪ List Bool :=
  encProd (encPPTParam n) encS

/-- Prepend a framed unary reserve potential `reserve s` to an encoded state `encS s`. -/
@[expose] def encWithReserve {S : Type} (encS : S ↪ List Bool) (reserve : S → ℕ) :
    S ↪ List Bool where
  toFun s := encProd encUnary encS (reserve s, s)
  inj' _ _ h := congrArg Prod.snd ((encProd encUnary encS).injective h)

/-- Exact encoded length of `encWithReserve encS reserve s`. -/
theorem length_encWithReserve {S : Type} (encS : S ↪ List Bool) (reserve : S → ℕ) (s : S) :
    (encWithReserve encS reserve s).length = 2 * reserve s + (encS s).length + 1 := by
  change (encProd encUnary encS (reserve s, s)).length = _
  enc_len

/-- Attaching a polynomial-time unary reserve to an encoded state is polynomial-time. -/
theorem computable_to_encWithReserve {S : Type} {encS : S ↪ List Bool} {reserve : S → ℕ}
    (hres : ComputableInPolyTime reserve encS encUnary) :
    ComputableInPolyTime id encS (encWithReserve encS reserve) :=
  (hres.prod ComputableInPolyTime.id').of_enc_eq fun _ => rfl

/-- Dropping the unary reserve prefix from `encWithReserve` is polynomial-time. -/
theorem computable_of_encWithReserve {S : Type} (encS : S ↪ List Bool) (reserve : S → ℕ) :
    ComputableInPolyTime id (encWithReserve encS reserve) encS :=
  (ComputableInPolyTime.snd encUnary encS).comp
    (ComputableInPolyTime.of_eq (f := fun s : S => (reserve s, s)) fun _ => rfl)

/-- Total polynomial-time decoder for `encWithReserve encS reserve`, discarding the prefix word and
decoding the trailing state with `dS`. -/
@[expose] def decWithReserve {S : Type} {encS : S ↪ List Bool} (dS : Decoder encS)
    (reserve : S → ℕ) (hres : ComputableInPolyTime reserve encS encUnary) :
    Decoder (encWithReserve encS reserve) where
  decode w := dS.decode (dropDelimited w)
  decode_enc s := by
    change dS.decode (dropDelimited (encProd encUnary encS (reserve s, s))) = s
    rw [encProd_apply, dropDelimited_delimit_append, dS.decode_enc]
  computable := by
    have hdrop : ComputableInPolyTime dropDelimited encBits encBits := by realize_ppt
    exact ((computable_to_encWithReserve hres).comp
      (dS.computableInPolyTime.comp hdrop)).exists_degree

/-- Lift an oracle-PPT handler over `encS` to `encWithReserve encS reserve` and raw
`encHandlerCall` wire words. -/
theorem ofReserve_branch {n : ℕ} {ιI S Q R ch : Type} {I : ιI → Type} {iI : WordInterface I}
    [Finite ch] {encS : S ↪ List Bool} (dS : Decoder encS) (reserve : S → ℕ)
    (hres : ComputableInPolyTime reserve encS encUnary) (port : WordPort Q R)
    {f : (PPTParam n × S) × Q → FunctionOracleComp iI.Channel (R × S)}
    (hf : IsOraclePPTOn (encProd (encParamState n encS) port.query)
      (encProd port.reply encS) f) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite ch) encBits)
      (encProd encBits encBits) fun x =>
        let (p, (_, w), sw) := x
        (fun r => (port.reply r.1, encWithReserve encS reserve r.2)) <$>
          f ((p, (decWithReserve dS reserve hres).decode sw), port.queryDecoder.decode w) := by
  let eR := encWithReserve encS reserve
  have hpre : ComputableInPolyTime id
      (encProd (encParamState n eR) port.query) (encProd (encParamState n encS) port.query) :=
    (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
      ((computable_of_encWithReserve encS reserve).comp
        ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))).prod (.snd _ _)
  have hpost : ComputableInPolyTime id (encProd port.reply encS) (encProd port.reply eR) :=
    (ComputableInPolyTime.fst _ _).prod ((computable_to_encWithReserve hres).comp (.snd _ _))
  have hfR : IsOraclePPTOn (encProd (encParamState n eR) port.query) (encProd port.reply eR) f :=
    ((hf.preprocess hpre).map hpost).of_eq fun _ => by simp
  exact (PPTCertificate.ofDecoder_branch (iI := iI)
    (decWithReserve dS reserve hres) port hfR).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl

/-- Build `Protocol.IsPPT` for a closed `ProbComp`-stepped protocol whose state admits a total
decoder `dS` and a polynomial-time unary reserve `reserve` keeping additive growth bounded by
`a * |query| + b p`. -/
theorem protocol_isPPT_of_reserve {n : ℕ} {S In Out NetQ NetR : Type}
    {encS : S ↪ List Bool} (dS : Decoder encS) (reserve : S → ℕ)
    (hres : ComputableInPolyTime reserve encS encUnary)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (init : ℕ → Finset (Fin n) → S)
    (partyStep : ℕ → Finset (Fin n) → Fin n × In → S → ProbComp (Option Out × S))
    (netStep : ℕ → Finset (Fin n) → NetQ → S → ProbComp (NetR × S))
    (hinit : ComputableInPolyTime (fun p : PPTParam n => init p.secParam p.corrupted)
      (encPPTParam n) encS)
    (hp : IsPPTOn (encProd (encParamState n encS) party.query) (encProd party.reply encS)
      fun x => partyStep x.1.1.secParam x.1.1.corrupted x.2 x.1.2)
    (hn : IsPPTOn (encProd (encParamState n encS) net.query) (encProd net.reply encS)
      fun x => netStep x.1.1.secParam x.1.1.corrupted x.2 x.1.2)
    (a : ℕ) (b : PPTParam n → ℕ) (hb : PolyBounded (fun p => (encPPTParam n p).length) b)
    (hpLen : ∀ (p : PPTParam n) q s y,
      y ∈ (partyStep p.secParam p.corrupted q s).eval.support →
      (encWithReserve encS reserve y.2).length ≤
        (encWithReserve encS reserve s).length + (a * (party.query q).length + b p))
    (hnLen : ∀ (p : PPTParam n) q s y,
      y ∈ (netStep p.secParam p.corrupted q s).eval.support →
      (encWithReserve encS reserve y.2).length ≤
        (encWithReserve encS reserve s).length + (a * (net.query q).length + b p)) :
    Protocol.IsPPT (fun κ C =>
      { State := S
        init := pure (init κ C)
        handle := fun q s => match q with
          | .inl pq => ProbOracleComp.sample (partyStep κ C pq s)
          | .inr nq => ProbOracleComp.sample (netStep κ C nq s) }) party net := by
  let dR := decWithReserve dS reserve hres
  let iE := WordInterface.protocol party net
  let M : Protocol n In Out NetQ NetR := fun κ C =>
    ⟨S, pure (init κ C), fun q s => match q with
      | .inl pq => ProbOracleComp.sample (partyStep κ C pq s)
      | .inr nq => ProbOracleComp.sample (netStep κ C nq s)⟩
  have htag : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
        let (_, (c, _), _) := x
        c)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) (encFinite iE.Channel) := by
    unfold encHandlerCall
    realize_ppt
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder dR
    init := (((computable_to_encWithReserve hres).comp hinit).encoding_comp.isPPTOn).congr
      fun _ => by simp
    normalize := WordCodec.computable_normalize_ofDecoder dR
    growth := fun p w => a * ((party.query (party.queryDecoder.decode w)).length +
      (net.query (net.queryDecoder.decode w)).length) + b p
    growth_poly := ((PolyBounded.const a).mul
      ((party.polyBounded_decodeQuery (encPPTParam n)).add
        (net.polyBounded_decodeQuery (encPPTParam n)))).add
      (hb.comp (g := Prod.fst)
        (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length)
    handle := by
      refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
        (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
          let (_, (c, _), _) := x
          c)
        (branch := fun c x =>
          let (p, (_, w), sw) := x
          wordHandle M WordInterface.empty iE (fun _ _ => WordCodec.ofDecoder dR) p (c, w) sw)
        htag ?_).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl
      rintro (⟨⟩ | ⟨⟩)
      · exact (ofReserve_branch (iI := WordInterface.empty) dS reserve hres party
          (WordInterface.empty.isOraclePPTOn_lowerWith_sample (lim := fun x => x.1.1.replyBound)
            hp)).congr fun ⟨_, ⟨_, _⟩, _⟩ _ _ _ => rfl
      · exact (ofReserve_branch (iI := WordInterface.empty) dS reserve hres net
          (WordInterface.empty.isOraclePPTOn_lowerWith_sample (lim := fun x => x.1.1.replyBound)
            hn)).congr fun ⟨_, ⟨_, _⟩, _⟩ _ _ _ => rfl
    preserve := fun p req s res hres' => by
      dsimp only [wordHandle] at hres'
      rw [dR.decode_enc, OracleComp.mem_supportWith_map_iff] at hres'
      obtain ⟨y, hy, rfl⟩ := hres'
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
      · refine (hpLen p _ s y (mem_support_of_lowerWith_sample hy)).trans ?_
        dsimp only [WordInterface.net]
        rw [Nat.mul_add]
        omega
      · refine (hnLen p _ s y (mem_support_of_lowerWith_sample hy)).trans ?_
        dsimp only [WordInterface.net]
        rw [Nat.mul_add]
        omega }⟩

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
