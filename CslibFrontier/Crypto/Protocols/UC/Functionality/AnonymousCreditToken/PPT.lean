/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Binary `WordPort` Codecs and Strict-PPT Certificate for `fact`

This module equips the note-faithful `(n + 1)`-party ideal anonymous credit token functionality
`fact` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) with
total binary `WordPort` presentations (`actInputPort`, `actPartyPort`, `actBackPort`) and a
uniform strict-PPT certificate (`fact_isPPT`).

## Encoding layout

Every numeric credit quantity (`amt`, `debit`, `refund`, `credit`, `totalGranted`, `totalSpent`,
`maxCredit`) and every handle (`reqId`, `sid`, `noteId`) uses **binary `encNat`** (never
`encUnary`), so arithmetic stays polynomial time in `κ` even for exponential credit ranges such as
`maxCredit κ = 2 ^ κ`.

* `actInputPort n`: query side encodes `ACTInput` as a right-nested sum of all eight constructors
  using `encBits`, `encNat`, `encBool`, `encOption encNat`, and `encUnit`; reply side
  `(actInputPort n).reply` encodes `ACTOutput n` as a right-nested sum of all six constructors
  (including `ACTOutput.issueResult (noteId? : Option ℕ)` and
  `ACTOutput.spendResult (result? : Option ACTSpendResult)`).
* `actPartyPort n`: `WordPort.party (actInputPort n)` for `Fin (n + 1) × ACTInput` /
  `Option (ACTOutput n)`.
* `actBackPort n`: `Unit ⊕ ℕ ⊕ ℕ` for `ACTBackQ` and
  `(List (ACTIssueView n) × List ACTSpendView) ⊕ Unit` for `ACTBackR n`.
* Private state codec: `ACTState n` places `notes` last (unframed, element weight `2`: `id`,
  `owner`, `credit`, and `refund` all carry equal weight `4`, and `ctx` carries weight `2`), while
  `issueReqs` and `spendReqs` precede it (element weight `4`, `phase` first inside each entry →
  `phase` weight `8`). Finalizing `decided → finalized` releases `ctx` (`16×`), `noteId` (`16×`),
  `amt`/`debit` (`8×`), and halves `refund` framing (`16× → 8×`), strictly paying for updates to
  `totalGranted` (`2×`), `totalSpent` (`2×`), and `notes` (`2× ctx + 4× credit/refund`), while the
  fresh note handle (`2 * reqId` or `2 * sid + 1`) is bounded by `req.length + 1`. Consequently,
  `24 * req.length + 4 * n + 128` bounds the **increase in encoded state length per activation**,
  independent of the current state `s` (it is neither a runtime formula nor a reply-length bound).

## Local strict-PPT vs. execution-wide reply bounds

`fact_isPPT` establishes `IdealFunctionality.IsPPT` (uniform strict polynomial-time initialization,
step execution, state normalization, and per-activation increase in encoded state length). All port
and state decoders are total and round-trip on encoded values; non-canonical words follow decoder
conventions rather than a reject-all rule (for example, `[]` decodes to `.poll` on `actBackPort`
and to `.issueReq [] 0` on `actInputPort`, which fails the positive-grant guard). Because
`ACTBackR.snapshot` lists all currently open issue and spend entries, its encoded reply length
grows with the number of unfinalized entries rather than admitting a state-independent
`Machine.IsReplyBounded` or unrestricted `Computational.ReplyCap`; callers linking `fact` via
`CslibFrontier/Crypto/Protocols/UC/PPT/Link.lean` supply a profile-specific reply cap for their
admission pattern.

## Main definitions

* `Cslib.Crypto.Protocols.UC.actFinDecoder`, `Cslib.Crypto.Protocols.UC.encACTSpendResult`,
  `Cslib.Crypto.Protocols.UC.encACTIssueView`, `Cslib.Crypto.Protocols.UC.encACTSpendView`,
  `Cslib.Crypto.Protocols.UC.ACTInSum`, `Cslib.Crypto.Protocols.UC.ACTOutSum`,
  `Cslib.Crypto.Protocols.UC.actInputEquiv`, `Cslib.Crypto.Protocols.UC.actOutputEquiv`,
  `Cslib.Crypto.Protocols.UC.actBackQEquiv`, `Cslib.Crypto.Protocols.UC.actBackREquiv`,
  `Cslib.Crypto.Protocols.UC.encACTInSum`, `Cslib.Crypto.Protocols.UC.encACTOutSum`: exposed
  binary port codecs and payload equivalences.
* `Cslib.Crypto.Protocols.UC.actInputPort`, `Cslib.Crypto.Protocols.UC.actPartyPort`,
  `Cslib.Crypto.Protocols.UC.actBackPort`: exposed total binary `WordPort` presentations.

## Main results

* `Cslib.Crypto.Protocols.UC.fact_isPPT`: uniform strict-PPT certificate for `fact` given a
  binary-encoded `maxCredit` (`encNat`) and a unary-encoded `ctxBound` (`encUnary`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance, spending, and `(V4)` range bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Total `WordPort` codecs (binary `encNat` for all amounts and handles) -/

/-- Total polynomial-time decoder for `encFinEnum (Fin (n + 1))`, decoding unary words modulo
`n + 1`. -/
@[expose] def actFinDecoder (n : ℕ) : Decoder (encFinEnum (Fin (n + 1))) where
  decode w := ⟨Decoder.unary.decode w % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  decode_enc i := Fin.ext (by
    change Decoder.unary.decode (encFinEnum (Fin (n + 1)) i) % (n + 1) = i.val
    rw [encFinEnum_fin_apply, Decoder.unary.decode_enc i.val]
    exact Nat.mod_eq_of_lt i.isLt)
  computable :=
    ((ComputableInPolyTime.unary_finMod (Nat.succ_pos n) (encFinEnum (Fin (n + 1)))).comp
      Decoder.unary.computableInPolyTime).exists_degree

/-- Binary wire encoding of `ACTSpendResult` as delimited `noteId` (`encNat`) followed by
`refund` (`encNat`). -/
enc_structure encACTSpendResult : ACTSpendResult where
  noteId : encNat,
  refund : encNat

/-- Right-nested sum payload representation of `ACTInput`. -/
abbrev ACTInSum : Type :=
  (List Bool × ℕ) ⊕ ℕ ⊕ (ℕ × List Bool × ℕ) ⊕ ℕ ⊕ Unit ⊕ (ℕ × Bool) ⊕ Unit ⊕ (ℕ × Option ℕ)

/-- Bijective payload representation of `ACTInput` as `ACTInSum`. -/
@[expose] def actInputEquiv : ACTInput ≃ ACTInSum where
  toFun
    | .issueReq c a => .inl (c, a)
    | .pollIssue r => .inr (.inl r)
    | .spendReq nid c d => .inr (.inr (.inl (nid, c, d)))
    | .pollSpend s => .inr (.inr (.inr (.inl s)))
    | .pollPendingIssue => .inr (.inr (.inr (.inr (.inl ()))))
    | .issueDecide r a => .inr (.inr (.inr (.inr (.inr (.inl (r, a))))))
    | .pollPendingSpend => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .spendRefund s r? => .inr (.inr (.inr (.inr (.inr (.inr (.inr (s, r?)))))))
  invFun
    | .inl (c, a) => .issueReq c a
    | .inr (.inl r) => .pollIssue r
    | .inr (.inr (.inl (nid, c, d))) => .spendReq nid c d
    | .inr (.inr (.inr (.inl s))) => .pollSpend s
    | .inr (.inr (.inr (.inr (.inl ())))) => .pollPendingIssue
    | .inr (.inr (.inr (.inr (.inr (.inl (r, a)))))) => .issueDecide r a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .pollPendingSpend
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (s, r?))))))) => .spendRefund s r?
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_, _⟩ | _ | ⟨_, _, _⟩ | _ | ⟨⟩ | ⟨_, _⟩ | ⟨⟩ | ⟨_, _⟩ <;> rfl

/-- Right-nested sum payload representation of `ACTOutput n`. -/
abbrev ACTOutSum (n : ℕ) : Type :=
  ℕ ⊕ Option ℕ ⊕ ℕ ⊕ Option ACTSpendResult ⊕
    (ℕ × Fin (n + 1) × List Bool × ℕ) ⊕ (ℕ × List Bool × ℕ)

/-- Bijective payload representation of `ACTOutput n` as `ACTOutSum n`. -/
@[expose] def actOutputEquiv (n : ℕ) : ACTOutput n ≃ ACTOutSum n where
  toFun
    | .issueId r => .inl r
    | .issueResult nid? => .inr (.inl nid?)
    | .spendId s => .inr (.inr (.inl s))
    | .spendResult res? => .inr (.inr (.inr (.inl res?)))
    | .pendingIssue r c ctx a => .inr (.inr (.inr (.inr (.inl (r, c, ctx, a)))))
    | .pendingSpend s ctx d => .inr (.inr (.inr (.inr (.inr (s, ctx, d)))))
  invFun
    | .inl r => .issueId r
    | .inr (.inl nid?) => .issueResult nid?
    | .inr (.inr (.inl s)) => .spendId s
    | .inr (.inr (.inr (.inl res?))) => .spendResult res?
    | .inr (.inr (.inr (.inr (.inl (r, c, ctx, a))))) => .pendingIssue r c ctx a
    | .inr (.inr (.inr (.inr (.inr (s, ctx, d))))) => .pendingSpend s ctx d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | _ | _ | _ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- Bijective payload representation of `ACTBackQ` as `Unit ⊕ ℕ ⊕ ℕ`. -/
@[expose] def actBackQEquiv : ACTBackQ ≃ Unit ⊕ ℕ ⊕ ℕ where
  toFun
    | .poll => .inl ()
    | .deliverIssue r => .inr (.inl r)
    | .deliverSpend s => .inr (.inr s)
  invFun
    | .inl () => .poll
    | .inr (.inl r) => .deliverIssue r
    | .inr (.inr s) => .deliverSpend s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | _ | _ <;> rfl

/-- Binary wire encoding of `ACTIssueView n`. -/
enc_structure encACTIssueView (n : ℕ) : ACTIssueView n where
  reqId : encNat,
  client : (encFinEnum (Fin (n + 1))),
  ctx : encBits,
  amt : encNat,
  decision : (encOption encBool)

/-- Binary wire encoding of `ACTSpendView`. -/
enc_structure encACTSpendView : ACTSpendView where
  sid : encNat,
  ctx : encBits,
  debit : encNat,
  decision : (encOption (encOption encNat))

/-- Bijective payload representation of `ACTBackR n` as
`(List (ACTIssueView n) × List ACTSpendView) ⊕ Unit`. -/
@[expose] def actBackREquiv (n : ℕ) :
    ACTBackR n ≃ (List (ACTIssueView n) × List ACTSpendView) ⊕ Unit where
  toFun
    | .snapshot i s => .inl (i, s)
    | .ack => .inr ()
  invFun
    | .inl (i, s) => .snapshot i s
    | .inr () => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl

/-- Binary wire encoding of `ACTInSum`. -/
@[expose] def encACTInSum : ACTInSum ↪ List Bool :=
  let eBN := encProd encBits encNat
  encSum eBN (encSum encNat (encSum (encProd encNat eBN) (encSum encNat
    (encSum encUnit (encSum (encProd encNat encBool)
      (encSum encUnit (encProd encNat (encOption encNat))))))))

/-- Binary wire encoding of `ACTOutSum n`. -/
@[expose] def encACTOutSum (n : ℕ) : ACTOutSum n ↪ List Bool :=
  let eBN := encProd encBits encNat
  encSum encNat (encSum (encOption encNat) (encSum encNat
    (encSum (encOption encACTSpendResult)
      (encSum (encProd encNat (encProd (encFinEnum (Fin (n + 1))) eBN))
        (encProd encNat eBN)))))

/-- Total binary word port for `ACTInput` / `ACTOutput n`, using binary `encNat` for all credit
amounts and handles. -/
@[expose] def actInputPort (n : ℕ) : WordPort ACTInput (ACTOutput n) :=
  let dBN := Decoder.pair Decoder.bits Decoder.nat
  let decSpendRes : Decoder encACTSpendResult :=
    (Decoder.pair Decoder.nat Decoder.nat).map
      (fun ⟨nid, rf⟩ => ⟨nid, rf⟩) (fun r => (r.noteId, r.refund)) (fun _ => rfl) (fun _ => rfl)
  let decIn : Decoder encACTInSum :=
    Decoder.sum dBN (Decoder.sum Decoder.nat (Decoder.sum (Decoder.pair Decoder.nat dBN)
      (Decoder.sum Decoder.nat (Decoder.sum Decoder.unit
        (Decoder.sum (Decoder.pair Decoder.nat Decoder.bool)
          (Decoder.sum Decoder.unit (Decoder.pair Decoder.nat (Decoder.option Decoder.nat))))))))
  let decOut : Decoder (encACTOutSum n) :=
    Decoder.sum Decoder.nat (Decoder.sum (Decoder.option Decoder.nat) (Decoder.sum Decoder.nat
      (Decoder.sum (Decoder.option decSpendRes)
        (Decoder.sum (Decoder.pair Decoder.nat (Decoder.pair (actFinDecoder n) dBN))
          (Decoder.pair Decoder.nat dBN)))))
  { query := actInputEquiv.toEmbedding.trans encACTInSum
    queryDecoder := decIn.mapEquiv actInputEquiv
    reply := (actOutputEquiv n).toEmbedding.trans (encACTOutSum n)
    replyDecoder := decOut.mapEquiv (actOutputEquiv n) }

/-- Total binary party word port for `(n + 1)`-party `fact`. -/
abbrev actPartyPort (n : ℕ) : WordPort (Fin (n + 1) × ACTInput) (Option (ACTOutput n)) :=
  WordPort.party (actInputPort n)

/-- Total binary backdoor word port for `(n + 1)`-party `fact`. -/
@[expose] def actBackPort (n : ℕ) : WordPort ACTBackQ (ACTBackR n) :=
  let encQ := encSum encUnit (encSum encNat encNat)
  let decQ := Decoder.sum Decoder.unit (Decoder.sum Decoder.nat Decoder.nat)
  let decIssueView : Decoder (encACTIssueView n) :=
    (Decoder.pair Decoder.nat (Decoder.pair (actFinDecoder n)
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat (Decoder.option Decoder.bool))))).map
      (fun ⟨rid, cl, c, a, dec⟩ => ⟨rid, cl, c, a, dec⟩)
      (fun v => (v.reqId, v.client, v.ctx, v.amt, v.decision)) (fun _ => rfl) (fun _ => rfl)
  let decSpendView : Decoder encACTSpendView :=
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.nat (Decoder.option (Decoder.option Decoder.nat))))).map
      (fun ⟨sid, c, d, dec⟩ => ⟨sid, c, d, dec⟩)
      (fun v => (v.sid, v.ctx, v.debit, v.decision)) (fun _ => rfl) (fun _ => rfl)
  let encR :=
    encSum (encProd (encList (encACTIssueView n)) (encList encACTSpendView)) encUnit
  let decR := Decoder.sum
    (Decoder.pair (Decoder.list decIssueView) (Decoder.list decSpendView)) Decoder.unit
  { query := actBackQEquiv.toEmbedding.trans encQ
    queryDecoder := decQ.mapEquiv actBackQEquiv
    reply := (actBackREquiv n).toEmbedding.trans encR
    replyDecoder := decR.mapEquiv (actBackREquiv n) }

/-! ### Private state encoding and additive state-growth bounds -/

private abbrev ACTIssuePhaseSum : Type :=
  (List Bool × ℕ) ⊕ (Bool × List Bool × ℕ) ⊕ Option ℕ

private abbrev ACTSpendPhaseSum : Type :=
  (ℕ × List Bool × ℕ) ⊕ (Option ℕ × ℕ × List Bool × ℕ) ⊕ Option ACTSpendResult

private def issuePhaseEquiv : ACTIssuePhase ≃ ACTIssuePhaseSum where
  toFun
    | .pending c a => .inl (c, a)
    | .decided acc c a => .inr (.inl (acc, c, a))
    | .finalized nid? => .inr (.inr nid?)
  invFun
    | .inl (c, a) => .pending c a
    | .inr (.inl (acc, c, a)) => .decided acc c a
    | .inr (.inr nid?) => .finalized nid?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ | _ <;> rfl

private def spendPhaseEquiv : ACTSpendPhase ≃ ACTSpendPhaseSum where
  toFun
    | .pending nid c d => .inl (nid, c, d)
    | .decided r? nid c d => .inr (.inl (r?, nid, c, d))
    | .finalized res? => .inr (.inr res?)
  invFun
    | .inl (nid, c, d) => .pending nid c d
    | .inr (.inl (r?, nid, c, d)) => .decided r? nid c d
    | .inr (.inr res?) => .finalized res?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | _ <;> rfl

private abbrev encIssuePhaseSum :=
  encSum (encProd encBits encNat)
    (encSum (encProd encBool (encProd encBits encNat)) (encOption encNat))

private abbrev encSpendPhaseSum :=
  encSum (encProd encNat (encProd encBits encNat))
    (encSum (encProd (encOption encNat) (encProd encNat (encProd encBits encNat)))
      (encOption encACTSpendResult))

private def encIssuePhase : ACTIssuePhase ↪ List Bool :=
  issuePhaseEquiv.toEmbedding.trans encIssuePhaseSum

private def encSpendPhase : ACTSpendPhase ↪ List Bool :=
  spendPhaseEquiv.toEmbedding.trans encSpendPhaseSum

private theorem encIssuePhase_pending (c : List Bool) (a : ℕ) :
    encIssuePhase (.pending c a) = false :: encProd encBits encNat (c, a) := rfl

private theorem encIssuePhase_decided (acc : Bool) (c : List Bool) (a : ℕ) :
    encIssuePhase (.decided acc c a) =
      true :: false :: encProd encBool (encProd encBits encNat) (acc, c, a) := rfl

private theorem encIssuePhase_finalized (nid? : Option ℕ) :
    encIssuePhase (.finalized nid?) = true :: true :: encOption encNat nid? := rfl

private theorem encSpendPhase_pending (nid : ℕ) (c : List Bool) (d : ℕ) :
    encSpendPhase (.pending nid c d) =
      false :: encProd encNat (encProd encBits encNat) (nid, c, d) := rfl

private theorem encSpendPhase_decided (r? : Option ℕ) (nid : ℕ) (c : List Bool) (d : ℕ) :
    encSpendPhase (.decided r? nid c d) =
      true :: false :: encProd (encOption encNat)
        (encProd encNat (encProd encBits encNat)) (r?, nid, c, d) := rfl

private theorem encSpendPhase_finalized (res? : Option ACTSpendResult) :
    encSpendPhase (.finalized res?) =
      true :: true :: encOption encACTSpendResult res? := rfl

private def issuePhaseDecoder : Decoder encIssuePhase :=
  let dBN := Decoder.pair Decoder.bits Decoder.nat
  (Decoder.sum dBN (Decoder.sum (Decoder.pair Decoder.bool dBN)
    (Decoder.option Decoder.nat))).mapEquiv issuePhaseEquiv

private def spendPhaseDecoder : Decoder encSpendPhase :=
  let dNBN := Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.nat)
  let decSpendRes : Decoder encACTSpendResult :=
    (Decoder.pair Decoder.nat Decoder.nat).map
      (fun ⟨nid, rf⟩ => ⟨nid, rf⟩) (fun r => (r.noteId, r.refund)) (fun _ => rfl) (fun _ => rfl)
  (Decoder.sum dNBN (Decoder.sum (Decoder.pair (Decoder.option Decoder.nat) dNBN)
    (Decoder.option decSpendRes))).mapEquiv spendPhaseEquiv

private enc_structure encACTIssueEntry (n : ℕ) : ACTIssueEntry n where
  phase : encIssuePhase,
  client : (encFinEnum (Fin (n + 1)))

private enc_structure encACTSpendEntry (n : ℕ) : ACTSpendEntry n where
  phase : encSpendPhase,
  client : (encFinEnum (Fin (n + 1)))

private enc_structure encACTNote (n : ℕ) : ACTNote n where
  id : encNat,
  owner : (encOption (encFinEnum (Fin (n + 1)))),
  credit : encNat,
  refund : encNat,
  ctx : encBits

private def encCorrupt (n : ℕ) : Finset (Fin (n + 1)) ↪ List Bool where
  toFun C := (List.finRange (n + 1)).map fun i => decide (i ∈ C)
  inj' C₁ C₂ h := by
    ext i
    have hget := congrArg (fun l => l[i.val]?) h
    rw [List.getElem?_eq_getElem (by simp [i.isLt]),
      List.getElem?_eq_getElem (by simp [i.isLt])] at hget
    simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq, decide_eq_decide] at hget
    exact hget

private theorem length_encCorrupt (n : ℕ) (C : Finset (Fin (n + 1))) :
    (encCorrupt n C).length = n + 1 := by
  change ((List.finRange (n + 1)).map fun i => decide (i ∈ C)).length = n + 1
  simp only [List.length_map, List.length_finRange]

private def corruptDecoder (n : ℕ) : Decoder (encCorrupt n) where
  decode w := Finset.univ.filter fun i : Fin (n + 1) => w.getD i.val false
  decode_enc C := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getD_eq_getElem?_getD]
    change (((List.finRange (n + 1)).map fun j => decide (j ∈ C))[i.val]?).getD false = true ↔
      i ∈ C
    rw [List.getElem?_eq_getElem (by simp [i.isLt])]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.getD_some,
      decide_eq_true_eq]
  computable := by
    have hpad : ComputableInPolyTime
        (fun w : List Bool =>
          w.take (n + 1) ++ (List.replicate (n + 1) false).take (n + 1 - w.length))
        encBits encBits := by
      have htake := ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const (n + 1))
      have hsub := ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.const (n + 1)).prod ComputableInPolyTime.length_bits)
      have hrep := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.const (List.replicate (n + 1) false)) hsub
      exact ComputableInPolyTime.bitsAppend htake hrep
    refine (hpad.of_enc_eq fun w => ?_).exists_degree
    simp only [encBits_apply]
    refine List.ext_getElem
      (by simp only [length_encCorrupt, List.length_append, List.length_take,
        List.length_replicate]; omega)
      fun k hk₁ hk₂ => ?_
    simp only [length_encCorrupt] at hk₁
    have hlhs : (encCorrupt n (Finset.univ.filter fun i : Fin (n + 1) => w.getD i.val false))[k] =
        decide (w[k]?.getD false = true) := by
      change ((List.finRange (n + 1)).map fun i =>
        decide (i ∈ Finset.univ.filter fun j : Fin (n + 1) => w.getD j.val false))[k] = _
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Finset.mem_filter,
        Finset.mem_univ, true_and, List.getD_eq_getElem?_getD]
    rw [hlhs]
    by_cases hkw : k < w.length
    · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take,
        List.getElem?_eq_getElem hkw, Option.getD_some]; simp
    · rw [List.getElem_append_right (by simp only [List.length_take]; omega), List.getElem_take,
        List.getElem_replicate, List.getElem?_eq_none (Nat.le_of_not_lt hkw), Option.getD_none]
      rfl

private enc_structure encACTState (n : ℕ) : ACTState n where
  secParam : encUnary,
  corrupt : (encCorrupt n),
  totalGranted : encNat,
  totalSpent : encNat,
  issueReqs : (encList (encACTIssueEntry n)),
  spendReqs : (encList (encACTSpendEntry n)),
  notes : (encList (encACTNote n))

private def issueEntryDecoder (n : ℕ) : Decoder (encACTIssueEntry n) :=
  (Decoder.pair issuePhaseDecoder (actFinDecoder n)).map
    (fun t => ⟨t.1, t.2⟩) (fun e => (e.phase, e.client)) (fun _ => rfl) (fun _ => rfl)

private def spendEntryDecoder (n : ℕ) : Decoder (encACTSpendEntry n) :=
  (Decoder.pair spendPhaseDecoder (actFinDecoder n)).map
    (fun t => ⟨t.1, t.2⟩) (fun e => (e.phase, e.client)) (fun _ => rfl) (fun _ => rfl)

private def actNoteDecoder (n : ℕ) : Decoder (encACTNote n) :=
  (Decoder.pair Decoder.nat (Decoder.pair (Decoder.option (actFinDecoder n))
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.bits)))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩)
    (fun e => (e.id, e.owner, e.credit, e.refund, e.ctx))
    (fun _ => rfl) (fun _ => rfl)

private def actStateDecoder (n : ℕ) : Decoder (encACTState n) :=
  (Decoder.pair Decoder.unary
    (Decoder.pair (corruptDecoder n)
      (Decoder.pair Decoder.nat
        (Decoder.pair Decoder.nat
          (Decoder.pair (Decoder.list (issueEntryDecoder n))
            (Decoder.pair (Decoder.list (spendEntryDecoder n))
              (Decoder.list (actNoteDecoder n)))))))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩)
    (fun s => (s.secParam, s.corrupt, s.totalGranted, s.totalSpent,
      s.issueReqs, s.spendReqs, s.notes))
    (fun _ => rfl) (fun _ => rfl)

private def actStateCodec (n : ℕ) : WordCodec (ACTState n) where
  enc := encACTState n
  decode := (actStateDecoder n).decode
  decode_enc := (actStateDecoder n).decode_enc

private theorem length_encACTState {n : ℕ} (s : ACTState n) :
    (encACTState n s).length =
      2 * s.secParam + 2 * (n + 1) + 2 * (encNat s.totalGranted).length +
      2 * (encNat s.totalSpent).length +
      2 * (encList (encACTIssueEntry n) s.issueReqs).length +
      2 * (encList (encACTSpendEntry n) s.spendReqs).length +
      (encList (encACTNote n) s.notes).length + 6 := by
  enc_len [encACTState_apply, length_encCorrupt]

private theorem length_encList_set_sub_le {α : Type} (enc : α ↪ List Bool) (l : List α) (h : ℕ)
    (x : α) (sub add : ℕ)
    (hb : ∀ e, l[h]? = some e → (enc x).length + sub ≤ (enc e).length + add) :
    (encList enc (l.set h x)).length + (if h < l.length then 2 * sub else 0) ≤
      (encList enc l).length + 2 * add := by
  induction l generalizing h with
  | nil => simp
  | cons a rest ih =>
    cases h with
    | zero =>
      have h0 := hb a rfl
      simp only [List.set_cons_zero, length_encList, List.map_cons, List.sum_cons,
        List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
      omega
    | succ h =>
      have hrec := ih h (fun e he => hb e he)
      simp only [List.set_cons_succ, length_encList, List.map_cons, List.sum_cons,
        List.length_cons, Nat.succ_lt_succ_iff] at hrec ⊢
      omega

private theorem length_encNat_add_sub_le (a b c : ℕ) :
    (encNat (a + b - c)).length ≤ (encNat a).length + (encNat b).length + 1 :=
  (length_encNat_mono (Nat.sub_le (a + b) c)).trans (length_encNat_add_le_add a b)

private theorem length_encNat_double_succ_le (k : ℕ) :
    (encNat (2 * k + 1)).length ≤ (encNat k).length + 1 := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  refine Nat.size_le.2 ?_
  have hk := Nat.lt_size_self k
  rw [Nat.pow_succ]; omega

private theorem length_encNat_double_le (k : ℕ) :
    (encNat (2 * k)).length ≤ (encNat k).length + 1 :=
  (length_encNat_mono (Nat.le_succ (2 * k))).trans (length_encNat_double_succ_le k)

private theorem length_encACTNote {n : ℕ} (e : ACTNote n) :
    (encACTNote n e).length =
      2 * (encNat e.id).length +
      2 * (encOption (encFinEnum (Fin (n + 1))) e.owner).length +
      2 * (encNat e.credit).length + 2 * (encNat e.refund).length + e.ctx.length + 4 := by
  enc_len [encACTNote_apply]

private theorem length_encOwner_le {n : ℕ} (owner : Option (Fin (n + 1))) :
    (encOption (encFinEnum (Fin (n + 1))) owner).length ≤ n + 1 := by
  cases owner with
  | none => simp
  | some i =>
    have hi : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
      simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
    enc_len

private theorem length_pairBitsNat_decode (w : List Bool) :
    2 * (undelimit w).length +
      (encNat (Decoder.nat.decode (dropDelimited w))).length ≤ w.length := by
  have h1 := length_undelimit_add_dropDelimited_le w
  have h2 := length_encNat_ofBits_le (dropDelimited w)
  change 2 * (undelimit w).length + (encNat (ofBits (dropDelimited w))).length ≤ w.length
  omega

private theorem length_tripleNatBitsNat_decode (w : List Bool) :
    2 * (encNat (Decoder.nat.decode (undelimit w))).length +
      2 * (undelimit (dropDelimited w)).length +
      (encNat (Decoder.nat.decode (dropDelimited (dropDelimited w)))).length ≤ w.length := by
  have h1 := length_undelimit_add_dropDelimited_le w
  have h2 : (encNat (Decoder.nat.decode (undelimit w))).length ≤ (undelimit w).length :=
    length_encNat_ofBits_le (undelimit w)
  have h3 := length_pairBitsNat_decode (dropDelimited w)
  omega

private theorem actInput_decode_len (n : ℕ) (w : List Bool) :
    (match (actInputPort n).queryDecoder.decode w with
      | .issueReq c a => 16 * c.length + 8 * (encNat a).length
      | .spendReq nid c d => 16 * (encNat nid).length + 16 * c.length + 8 * (encNat d).length
      | .spendRefund _ r? => 16 * (encOption encNat r?).length
      | _ => 0) ≤ 16 * w.length := by
  change (match actInputEquiv.symm _ with
    | .issueReq c a => 16 * c.length + 8 * (encNat a).length
    | .spendReq nid c d => 16 * (encNat nid).length + 16 * c.length + 8 * (encNat d).length
    | .spendRefund _ r? => 16 * (encOption encNat r?).length
    | _ => 0) ≤ 16 * w.length
  cases h0 : w.headD false
  · simp only [Decoder.sum, h0, Bool.false_eq_true, ↓reduceIte, actInputEquiv, Decoder.pair,
      Decoder.bits, Equiv.coe_fn_symm_mk, id_eq]
    have hp := length_pairBitsNat_decode w.tail
    have ht : w.tail.length ≤ w.length := by simp only [List.length_tail]; exact Nat.sub_le _ 1
    change 16 * (undelimit w.tail).length +
      8 * (encNat (Decoder.nat.decode (dropDelimited w.tail))).length ≤ 16 * w.length
    omega
  · cases h1 : w.tail.headD false
    · simp only [Decoder.sum, h0, h1, Bool.false_eq_true, ↓reduceIte, actInputEquiv,
        Equiv.coe_fn_symm_mk]; exact Nat.zero_le _
    · cases h2 : w.tail.tail.headD false
      · simp only [Decoder.sum, h0, h1, h2, Bool.false_eq_true, ↓reduceIte, actInputEquiv,
          Decoder.pair, Decoder.bits, Equiv.coe_fn_symm_mk, id_eq]
        set v := w.tail.tail.tail
        have hp := length_tripleNatBitsNat_decode v
        have ht : v.length ≤ w.length := by simp only [v, List.length_tail]; omega
        change 16 * (encNat (Decoder.nat.decode (undelimit v))).length +
          16 * (undelimit (dropDelimited v)).length +
          8 * (encNat (Decoder.nat.decode (dropDelimited (dropDelimited v)))).length ≤ 16 * w.length
        omega
      · cases h3 : w.tail.tail.tail.headD false
        · simp only [Decoder.sum, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, actInputEquiv,
            Equiv.coe_fn_symm_mk]; exact Nat.zero_le _
        · cases h4 : w.tail.tail.tail.tail.headD false
          · simp only [Decoder.sum, h0, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
              actInputEquiv, Equiv.coe_fn_symm_mk]; exact Nat.zero_le _
          · cases h5 : w.tail.tail.tail.tail.tail.headD false
            · simp only [Decoder.sum, h0, h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte,
                actInputEquiv, Equiv.coe_fn_symm_mk]; exact Nat.zero_le _
            · cases h6 : w.tail.tail.tail.tail.tail.tail.headD false
              · simp only [Decoder.sum, h0, h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte,
                  actInputEquiv, Equiv.coe_fn_symm_mk]; exact Nat.zero_le _
              · simp only [Decoder.sum, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, actInputEquiv,
                  Decoder.pair, Decoder.option, Equiv.coe_fn_symm_mk]
                set u := dropDelimited w.tail.tail.tail.tail.tail.tail.tail
                have hu : u.length ≤ w.length :=
                  (length_dropDelimited_le _).trans (by simp only [List.length_tail]; omega)
                change 16 * (encOption encNat
                  (if u.isEmpty then none else some (Decoder.nat.decode u.tail))).length ≤
                  16 * w.length
                split_ifs with he
                · enc_len
                · have hpos : 0 < u.length :=
                    List.length_pos_of_ne_nil fun h => by simp [h] at he
                  have ho : (encNat (Decoder.nat.decode u.tail)).length ≤ u.tail.length :=
                    length_encNat_ofBits_le u.tail
                  simp only [List.length_tail] at ho
                  enc_len [List.length_tail]

private theorem actBackQ_decode_len (n : ℕ) (w : List Bool) :
    (match (actBackPort n).queryDecoder.decode w with
      | .poll => 0
      | .deliverIssue rid => (encNat rid).length
      | .deliverSpend sid => (encNat sid).length) ≤ w.length := by
  change (match actBackQEquiv.symm _ with
    | .poll => 0
    | .deliverIssue rid => (encNat rid).length
    | .deliverSpend sid => (encNat sid).length) ≤ w.length
  cases h0 : w.headD false
  · simp only [Decoder.sum, h0, Bool.false_eq_true, ↓reduceIte, actBackQEquiv, Equiv.coe_fn_symm_mk]
    exact Nat.zero_le _
  · cases h1 : w.tail.headD false <;>
    · simp only [Decoder.sum, h0, h1, Bool.false_eq_true, ↓reduceIte, actBackQEquiv,
        Equiv.coe_fn_symm_mk]
      have ho : (encNat (Decoder.nat.decode w.tail.tail)).length ≤ w.tail.tail.length :=
        length_encNat_ofBits_le w.tail.tail
      simp only [List.length_tail] at ho; omega

private theorem fact_preserve_onInput_issuer (n : ℕ) (maxCredit ctxBound : ℕ → ℕ)
    (x : ACTInput) (s : ACTState n) (B : ℕ)
    (hx : (match x with
      | .issueReq c a => 16 * c.length + 8 * (encNat a).length
      | .spendReq nid c d => 16 * (encNat nid).length + 16 * c.length + 8 * (encNat d).length
      | .spendRefund _ r? => 16 * (encOption encNat r?).length
      | _ => 0) ≤ B) :
    (encACTState n (factOnInput maxCredit ctxBound 0 x s).2).length ≤
      (encACTState n s).length + (B + 4 * n + 128) := by
  cases x <;> dsimp only [factOnInput] <;> simp only [↓reduceIte]
  all_goals try exact Nat.le_add_right _ _
  · rename_i rid acc
    cases he : s.issueReqs[rid]? with
    | none => exact Nat.le_add_right _ _
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | decided _ _ _ | finalized _ => exact Nat.le_add_right _ _
      | pending c a =>
        rw [length_encACTState, length_encACTState]
        have hset := length_encList_set_sub_le (encACTIssueEntry n) s.issueReqs rid
          ⟨.decided acc c a, cl⟩ 0 8 (fun e' he' => by
            rw [he] at he'; cases he'
            enc_len [encACTIssueEntry_apply, encIssuePhase_pending, encIssuePhase_decided])
        dsimp only at hset ⊢; omega
  · rename_i sid r?
    split_ifs
    · cases he : s.spendReqs[sid]? with
      | none => exact Nat.le_add_right _ _
      | some e =>
        rcases e with ⟨ph, cl⟩
        cases ph with
        | decided _ _ _ _ | finalized _ => exact Nat.le_add_right _ _
        | pending nid c d =>
          rw [length_encACTState, length_encACTState]
          have hset := length_encList_set_sub_le (encACTSpendEntry n) s.spendReqs sid
            ⟨.decided r? nid c d, cl⟩ 0 (4 * (encOption encNat r?).length + 4) (fun e' he' => by
              rw [he] at he'; cases he'
              enc_len [encACTSpendEntry_apply, encSpendPhase_pending, encSpendPhase_decided])
          dsimp only at hx hset ⊢; omega
    · exact Nat.le_add_right _ _

private theorem fact_preserve_onInput_client (n : ℕ) (maxCredit ctxBound : ℕ → ℕ)
    {i : Fin (n + 1)} (hi : i ≠ 0) (x : ACTInput) (s : ACTState n) (B : ℕ)
    (hx : (match x with
      | .issueReq c a => 16 * c.length + 8 * (encNat a).length
      | .spendReq nid c d => 16 * (encNat nid).length + 16 * c.length + 8 * (encNat d).length
      | .spendRefund _ r? => 16 * (encOption encNat r?).length
      | _ => 0) ≤ B) :
    (encACTState n (factOnInput maxCredit ctxBound i x s).2).length ≤
      (encACTState n s).length + (B + 4 * n + 128) := by
  have hfin : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
    simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
  cases x <;> dsimp only [factOnInput] <;> simp only [hi, ↓reduceIte]
  all_goals try exact Nat.le_add_right _ _
  · rename_i c a
    split_ifs
    · dsimp only at hx ⊢
      rw [length_encACTState, length_encACTState]
      enc_len [encList_append, encACTIssueEntry_apply, encIssuePhase_pending]
    · exact Nat.le_add_right _ _
  · split <;> first | exact Nat.le_add_right _ _ | (split_ifs <;> exact Nat.le_add_right _ _)
  · rename_i nid c d
    split_ifs
    · cases s.noteOf i nid c with
      | none => exact Nat.le_add_right _ _
      | some note =>
        dsimp only
        split_ifs
        · dsimp only at hx ⊢
          rw [length_encACTState, length_encACTState]
          enc_len [encList_append, encACTSpendEntry_apply, encSpendPhase_pending]
        · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  · split <;> first | exact Nat.le_add_right _ _ | (split_ifs <;> exact Nat.le_add_right _ _)

private theorem fact_preserve_onInput (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) (req : List Bool)
    (s : ACTState n) (result : Option (ACTOutput n) × ACTState n)
    (hr : result ∈ (ProbComp.eval
      (((fact n maxCredit ctxBound).onInput
        ((actPartyPort n).queryDecoder.decode req).1
        ((actPartyPort n).queryDecoder.decode req).2).run s)).support) :
    (encACTState n result.2).length ≤
      (encACTState n s).length + (24 * req.length + 4 * n + 128) := by
  change result ∈ (PMF.pure _).support at hr
  rw [PMF.mem_support_pure_iff] at hr
  subst hr
  set i := ((actPartyPort n).queryDecoder.decode req).1
  set x := ((actPartyPort n).queryDecoder.decode req).2
  have hx := (actInput_decode_len n (dropDelimited req)).trans
    (Nat.mul_le_mul_left 16 (length_dropDelimited_le req))
  by_cases hi : i = 0
  · rw [hi]; exact (fact_preserve_onInput_issuer n maxCredit ctxBound x s _ hx).trans (by omega)
  · exact (fact_preserve_onInput_client n maxCredit ctxBound hi x s _ hx).trans (by omega)

private theorem fact_preserve_deliverIssue (n : ℕ) (maxCredit : ℕ → ℕ) (rid : ℕ)
    (s : ACTState n) :
    (encACTState n (factOnBackdoor maxCredit (.deliverIssue rid) s).2).length ≤
      (encACTState n s).length + (12 * (encNat rid).length + 4 * n + 64) := by
  dsimp only [factOnBackdoor]
  cases he : s.issueReqs[rid]? with
  | none => exact Nat.le_add_right _ _
  | some e =>
    have hlt : rid < s.issueReqs.length := (List.getElem?_eq_some_iff.mp he).1
    rcases e with ⟨ph, cl⟩
    cases ph with
    | pending _ _ | finalized _ => exact Nat.le_add_right _ _
    | decided acc c a =>
      dsimp only [ACTState.settleIssue]
      split_ifs
      · rw [length_encACTState, length_encACTState]
        have hset := length_encList_set_sub_le (encACTIssueEntry n) s.issueReqs rid
          ⟨.finalized (some (2 * rid)), cl⟩
          (4 * c.length + 2 * (encNat a).length) (2 * (encNat (2 * rid)).length) (fun e' he' => by
            rw [he] at he'; cases he'
            enc_len [encACTIssueEntry_apply, encIssuePhase_decided, encIssuePhase_finalized])
        simp only [hlt, ↓reduceIte] at hset
        have hg := length_encNat_add_le_add s.totalGranted a
        have h2r := length_encNat_double_le rid
        have hown := length_encOwner_le (actOwnerOf s.corrupt cl)
        have h0 : (encNat 0).length = 0 := rfl
        dsimp only at hset ⊢
        enc_len [length_encACTNote]
      · rw [length_encACTState, length_encACTState]
        have hset := length_encList_set_sub_le (encACTIssueEntry n) s.issueReqs rid
          ⟨.finalized none, cl⟩ 0 0 (fun e' he' => by
            rw [he] at he'; cases he'
            enc_len [encACTIssueEntry_apply, encIssuePhase_decided, encIssuePhase_finalized])
        dsimp only at hset ⊢; omega

private theorem fact_preserve_deliverSpend (n : ℕ) (maxCredit : ℕ → ℕ) (sid : ℕ)
    (s : ACTState n) :
    (encACTState n (factOnBackdoor maxCredit (.deliverSpend sid) s).2).length ≤
      (encACTState n s).length + (20 * (encNat sid).length + 64) := by
  dsimp only [factOnBackdoor]
  cases he : s.spendReqs[sid]? with
  | none => exact Nat.le_add_right _ _
  | some e =>
    have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.mp he).1
    rcases e with ⟨ph, cl⟩
    cases ph with
    | pending _ _ _ | finalized _ => exact Nat.le_add_right _ _
    | decided r? nid c d =>
      have hrej : (encACTState n
          { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, cl⟩ }).length ≤
          (encACTState n s).length + (20 * (encNat sid).length + 64) := by
        rw [length_encACTState, length_encACTState]
        have hset := length_encList_set_sub_le (encACTSpendEntry n) s.spendReqs sid
          ⟨.finalized none, cl⟩ 0 0 (fun e' he' => by
            rw [he] at he'; cases he'
            enc_len [encACTSpendEntry_apply, encSpendPhase_decided, encSpendPhase_finalized])
        dsimp only at hset ⊢; omega
      dsimp only [ACTState.settleSpend]
      cases r? with
      | none => exact hrej
      | some r =>
        cases hf : findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) c with
        | none => exact hrej
        | some p =>
          rcases p with ⟨old, idx⟩
          dsimp only
          split_ifs
          · rw [length_encACTState, length_encACTState]
            obtain ⟨hget, -, hown, hctx⟩ := findACTNoteIdx_eq_some_spec hf
            have hset := length_encList_set_sub_le (encACTSpendEntry n) s.spendReqs sid
              ⟨.finalized (some ⟨2 * sid + 1, r⟩), cl⟩
              (2 * (encNat r).length + 4 * (encNat nid).length +
                4 * c.length + 2 * (encNat d).length)
              (4 * (encNat (2 * sid + 1)).length) (fun e' he' => by
                rw [he] at he'; cases he'
                enc_len [encACTSpendEntry_apply, encSpendPhase_decided, encSpendPhase_finalized,
                  encACTSpendResult_apply])
            simp only [hlt, ↓reduceIte] at hset
            have hnotes := length_encList_set_sub_le (encACTNote n) s.notes idx
              ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - d, r, c⟩ 0
              (2 * (encNat (2 * sid + 1)).length + 2 * (encNat r).length + 2) (fun e' he' => by
                rw [hget] at he'; cases he'
                have hcr := length_encNat_add_sub_le old.credit old.refund d
                simp only [length_encACTNote, ACTNote.balance, hown, hctx] at hcr ⊢; omega)
            have hg := length_encNat_add_le_add s.totalGranted r
            have hsp := length_encNat_add_le_add s.totalSpent d
            have h2s := length_encNat_double_succ_le sid
            dsimp only at hset hnotes ⊢; omega
          · exact hrej

private theorem fact_preserve_onBackdoor (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) (req : List Bool)
    (s : ACTState n) (result : ACTBackR n × ACTState n)
    (hr : result ∈ (ProbComp.eval
      (((fact n maxCredit ctxBound).onBackdoor
        ((actBackPort n).queryDecoder.decode req)).run s)).support) :
    (encACTState n result.2).length ≤
      (encACTState n s).length + (24 * req.length + 4 * n + 128) := by
  change result ∈ (PMF.pure _).support at hr
  rw [PMF.mem_support_pure_iff] at hr
  subst hr
  have hq := actBackQ_decode_len n req
  cases hdec : (actBackPort n).queryDecoder.decode req with
  | poll => dsimp only [factOnBackdoor]; omega
  | deliverIssue rid =>
    rw [hdec] at hq; dsimp only at hq
    exact (fact_preserve_deliverIssue n maxCredit rid s).trans (by omega)
  | deliverSpend sid =>
    rw [hdec] at hq; dsimp only at hq
    exact (fact_preserve_deliverSpend n maxCredit sid s).trans (by omega)

/-! ### Polynomial-time combinators, `@[local fun_prop]` constructors, and shared dispatch -/

attribute [local fun_prop]
  encACTSpendResult_mk_polyTime encACTIssueView_mk_polyTime encACTSpendView_mk_polyTime
  encACTIssueEntry_mk_polyTime encACTSpendEntry_mk_polyTime encACTNote_mk_polyTime
  encACTState_mk_polyTime

@[local fun_prop]
private theorem computable_actGet?_bin {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {list : γ → List α} {idx : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => (list x)[idx x]?) encIn (encOption encA) := by
  have hlen := (ComputableInPolyTime.length_list encA).comp hlist
  have hdrop := ComputableInPolyTime.listDropWithInput hlist
    (ComputableInPolyTime.binary_min_unary' hlen hidx)
  refine ((ComputableInPolyTime.head? encA).comp hdrop).of_enc_eq fun x => ?_
  by_cases h : idx x < (list x).length
  · simp [Nat.min_eq_right h.le, List.head?_drop]
  · simp [Nat.min_eq_left (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt h)]

@[local fun_prop]
private theorem computable_actSet_bin {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {list : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).set (idx x) (val x)) encIn (encList encA) := by
  have hlen := (ComputableInPolyTime.length_list encA).comp hlist
  have hlt := ComputableInPolyTime.binary_lt' hidx (ComputableInPolyTime.unary_to_binary.comp hlen)
  have hset := ComputableInPolyTime.listSetWithInput encA hlist
    (ComputableInPolyTime.binary_min_unary' hlen hidx) hval
  refine (ComputableInPolyTime.ite_decide hlt hset hlist).of_enc_eq fun x => ?_
  by_cases h : idx x < (list x).length
  · simp [h, Nat.min_eq_right h.le]
  · simp [h, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

@[local fun_prop]
private theorem computable_two_mul {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => 2 * f x) encIn encNat :=
  (ComputableInPolyTime.binary_add' hf hf).of_enc_eq fun _ => congrArg encNat (by omega)

@[local fun_prop]
private theorem computable_actOwnerOf {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {C : γ → Finset (Fin (n + 1))} {i : γ → Fin (n + 1)}
    (hC : ComputableInPolyTime C encIn (encCorrupt n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin (n + 1)))) :
    ComputableInPolyTime (fun x => actOwnerOf (C x) (i x)) encIn
      (encOption (encFinEnum (Fin (n + 1)))) :=
  (ComputableInPolyTime.of_finite (fun p : Finset (Fin (n + 1)) × Fin (n + 1) =>
    actOwnerOf p.1 p.2)).comp (hC.prod hi)

@[local fun_prop]
private theorem computable_issuePhaseEquiv {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ACTIssuePhase} (hf : ComputableInPolyTime f encIn encIssuePhase) :
    ComputableInPolyTime (fun x => issuePhaseEquiv (f x)) encIn encIssuePhaseSum :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhaseEquiv {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ACTSpendPhase} (hf : ComputableInPolyTime f encIn encSpendPhase) :
    ComputableInPolyTime (fun x => spendPhaseEquiv (f x)) encIn encSpendPhaseSum :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_issuePhase_pending {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → List Bool} {a : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encBits) (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => ACTIssuePhase.pending (c x) (a x)) encIn encIssuePhase :=
  ((ComputableInPolyTime.sumInl _ _).comp (hc.prod ha) : ComputableInPolyTime
    (fun x => (Sum.inl (c x, a x) : ACTIssuePhaseSum)) encIn encIssuePhaseSum).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem computable_issuePhase_decided {γ : Type} {encIn : γ ↪ List Bool}
    {acc : γ → Bool} {c : γ → List Bool} {a : γ → ℕ}
    (hacc : ComputableInPolyTime acc encIn encBool)
    (hc : ComputableInPolyTime c encIn encBits) (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => ACTIssuePhase.decided (acc x) (c x) (a x)) encIn encIssuePhase :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp
    (hacc.prod (hc.prod ha))) : ComputableInPolyTime
    (fun x => (Sum.inr (Sum.inl (acc x, c x, a x)) : ACTIssuePhaseSum))
    encIn encIssuePhaseSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_issuePhase_finalized {γ : Type} {encIn : γ ↪ List Bool}
    {nid? : γ → Option ℕ} (h : ComputableInPolyTime nid? encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => ACTIssuePhase.finalized (nid? x)) encIn encIssuePhase :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp h) :
    ComputableInPolyTime (fun x => (Sum.inr (Sum.inr (nid? x)) : ACTIssuePhaseSum))
      encIn encIssuePhaseSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhase_pending {γ : Type} {encIn : γ ↪ List Bool}
    {nid : γ → ℕ} {c : γ → List Bool} {d : γ → ℕ}
    (hnid : ComputableInPolyTime nid encIn encNat)
    (hc : ComputableInPolyTime c encIn encBits) (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => ACTSpendPhase.pending (nid x) (c x) (d x)) encIn encSpendPhase :=
  ((ComputableInPolyTime.sumInl _ _).comp (hnid.prod (hc.prod hd)) : ComputableInPolyTime
    (fun x => (Sum.inl (nid x, c x, d x) : ACTSpendPhaseSum)) encIn encSpendPhaseSum).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhase_decided {γ : Type} {encIn : γ ↪ List Bool}
    {r? : γ → Option ℕ} {nid : γ → ℕ} {c : γ → List Bool} {d : γ → ℕ}
    (hr : ComputableInPolyTime r? encIn (encOption encNat))
    (hnid : ComputableInPolyTime nid encIn encNat)
    (hc : ComputableInPolyTime c encIn encBits) (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => ACTSpendPhase.decided (r? x) (nid x) (c x) (d x))
      encIn encSpendPhase :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp
    (hr.prod (hnid.prod (hc.prod hd)))) : ComputableInPolyTime
    (fun x => (Sum.inr (Sum.inl (r? x, nid x, c x, d x)) : ACTSpendPhaseSum))
    encIn encSpendPhaseSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhase_finalized {γ : Type} {encIn : γ ↪ List Bool}
    {res? : γ → Option ACTSpendResult}
    (h : ComputableInPolyTime res? encIn (encOption encACTSpendResult)) :
    ComputableInPolyTime (fun x => ACTSpendPhase.finalized (res? x)) encIn encSpendPhase :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp h) :
    ComputableInPolyTime (fun x => (Sum.inr (Sum.inr (res? x)) : ACTSpendPhaseSum))
      encIn encSpendPhaseSum).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_issueId {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {r : γ → ℕ} (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.issueId (n := n) (r x)) encIn (actInputPort n).reply :=
  ((ComputableInPolyTime.sumInl _ _).comp hr : ComputableInPolyTime
    (fun x => (Sum.inl (r x) : ACTOutSum n)) encIn (encACTOutSum n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_issueResult {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {nid? : γ → Option ℕ} (h : ComputableInPolyTime nid? encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => ACTOutput.issueResult (n := n) (nid? x))
      encIn (actInputPort n).reply :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp h) :
    ComputableInPolyTime (fun x => (Sum.inr (Sum.inl (nid? x)) : ACTOutSum n))
      encIn (encACTOutSum n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_spendId {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {s : γ → ℕ} (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.spendId (n := n) (s x)) encIn (actInputPort n).reply :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInl _ _).comp hs)) : ComputableInPolyTime
    (fun x => (Sum.inr (Sum.inr (Sum.inl (s x))) : ACTOutSum n))
    encIn (encACTOutSum n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_spendResult {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {res? : γ → Option ACTSpendResult}
    (h : ComputableInPolyTime res? encIn (encOption encACTSpendResult)) :
    ComputableInPolyTime (fun x => ACTOutput.spendResult (n := n) (res? x))
      encIn (actInputPort n).reply :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp h))) :
    ComputableInPolyTime (fun x => (Sum.inr (Sum.inr (Sum.inr (Sum.inl (res? x)))) : ACTOutSum n))
      encIn (encACTOutSum n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_pendingIssue {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {r a : γ → ℕ} {cl : γ → Fin (n + 1)} {ctx : γ → List Bool}
    (hr : ComputableInPolyTime r encIn encNat)
    (hcl : ComputableInPolyTime cl encIn (encFinEnum (Fin (n + 1))))
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.pendingIssue (r x) (cl x) (ctx x) (a x))
      encIn (actInputPort n).reply :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInl _ _).comp (hr.prod (hcl.prod (hctx.prod ha))))))) :
    ComputableInPolyTime (fun x =>
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r x, cl x, ctx x, a x))))) : ACTOutSum n))
      encIn (encACTOutSum n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_pendingSpend {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {s d : γ → ℕ} {ctx : γ → List Bool}
    (hs : ComputableInPolyTime s encIn encNat)
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.pendingSpend (n := n) (s x) (ctx x) (d x))
      encIn (actInputPort n).reply :=
  ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp (hs.prod (hctx.prod hd)))))) :
    ComputableInPolyTime (fun x =>
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s x, ctx x, d x))))) : ACTOutSum n))
      encIn (encACTOutSum n)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actBackR_snapshot {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {is : γ → List (ACTIssueView n)} {sp : γ → List ACTSpendView}
    (hi : ComputableInPolyTime is encIn (encList (encACTIssueView n)))
    (hs : ComputableInPolyTime sp encIn (encList encACTSpendView)) :
    ComputableInPolyTime (fun x => ACTBackR.snapshot (is x) (sp x))
      encIn (actBackPort n).reply :=
  ((ComputableInPolyTime.sumInl _ encUnit).comp (hi.prod hs)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actNote_balance {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {note : γ → ACTNote n} (h : ComputableInPolyTime note encIn (encACTNote n)) :
    ComputableInPolyTime (fun x => (note x).balance) encIn encNat :=
  ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem computable_actNote_canSpend {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {bound debit : γ → ℕ} {note : γ → ACTNote n}
    (hB : ComputableInPolyTime bound encIn encNat)
    (hD : ComputableInPolyTime debit encIn encNat)
    (hN : ComputableInPolyTime note encIn (encACTNote n)) :
    ComputableInPolyTime (fun x => (note x).canSpend (bound x) (debit x)) encIn encBool := by
  have h : ComputableInPolyTime (fun x =>
      ((decide (debit x < bound x) && decide ((note x).credit < bound x)) &&
        (decide ((note x).refund < bound x) && decide (debit x ≤ (note x).balance))) &&
        decide ((note x).balance - debit x < bound x)) encIn encBool := by fun_prop
  exact h.of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by
    simp only [ACTNote.canSpend, Bool.and_eq_true, decide_eq_true_eq, and_assoc]))

@[local fun_prop]
private theorem computable_findACTNoteIdx {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {notes : γ → List (ACTNote n)} {nid : γ → ℕ}
    {own : γ → Option (Fin (n + 1))} {ctx : γ → List Bool}
    (hN : ComputableInPolyTime notes encIn (encList (encACTNote n)))
    (hId : ComputableInPolyTime nid encIn encNat)
    (hOwn : ComputableInPolyTime own encIn (encOption (encFinEnum (Fin (n + 1)))))
    (hCtx : ComputableInPolyTime ctx encIn encBits) :
    ComputableInPolyTime (fun x => findACTNoteIdx (notes x) (nid x) (own x) (ctx x))
      encIn (encOption (encProd (encACTNote n) encUnary)) :=
  ComputableInPolyTime.findWithInput (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem computable_actNoteOf {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {s : γ → ACTState n} {i : γ → Fin (n + 1)} {nid : γ → ℕ} {ctx : γ → List Bool}
    (hS : ComputableInPolyTime s encIn (encACTState n))
    (hI : ComputableInPolyTime i encIn (encFinEnum (Fin (n + 1))))
    (hId : ComputableInPolyTime nid encIn encNat)
    (hCtx : ComputableInPolyTime ctx encIn encBits) :
    ComputableInPolyTime (fun x => (s x).noteOf (i x) (nid x) (ctx x))
      encIn (encOption (encACTNote n)) :=
  (ComputableInPolyTime.optionMapWithInput
    (computable_findACTNoteIdx (by fun_prop) hId (by fun_prop) hCtx)
    (f := fun _ (p : ACTNote n × ℕ) => p.1) (by fun_prop)).of_enc_eq fun _ => rfl

private theorem computable_sum3 {γ δ α₁ α₂ α₃ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {e₁ : α₁ ↪ List Bool} {e₂ : α₂ ↪ List Bool} {e₃ : α₃ ↪ List Bool}
    {f₁ : γ × α₁ → δ} {f₂ : γ × α₂ → δ} {f₃ : γ × α₃ → δ}
    (h₁ : ComputableInPolyTime f₁ (encProd eg e₁) ed)
    (h₂ : ComputableInPolyTime f₂ (encProd eg e₂) ed)
    (h₃ : ComputableInPolyTime f₃ (encProd eg e₃) ed) :
    ComputableInPolyTime
      (fun p : γ × (α₁ ⊕ α₂ ⊕ α₃) =>
        Sum.elim (fun a => f₁ (p.1, a))
          (Sum.elim (fun b => f₂ (p.1, b)) (fun c => f₃ (p.1, c))) p.2)
      (encProd eg (encSum e₁ (encSum e₂ e₃))) ed :=
  ComputableInPolyTime.sumElimSnd (left := fun g a => f₁ (g, a))
    (right := fun g s => Sum.elim (fun b => f₂ (g, b)) (fun c => f₃ (g, c)) s) h₁
    (ComputableInPolyTime.sumElimSnd (left := fun g b => f₂ (g, b))
      (right := fun g c => f₃ (g, c)) h₂ h₃)

private theorem computable_act_sum8 {γ δ α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {e₁ : α₁ ↪ List Bool} {e₂ : α₂ ↪ List Bool} {e₃ : α₃ ↪ List Bool} {e₄ : α₄ ↪ List Bool}
    {e₅ : α₅ ↪ List Bool} {e₆ : α₆ ↪ List Bool} {e₇ : α₇ ↪ List Bool} {e₈ : α₈ ↪ List Bool}
    {f₁ : γ → α₁ → δ} {f₂ : γ → α₂ → δ} {f₃ : γ → α₃ → δ} {f₄ : γ → α₄ → δ}
    {f₅ : γ → α₅ → δ} {f₆ : γ → α₆ → δ} {f₇ : γ → α₇ → δ} {f₈ : γ → α₈ → δ}
    (h₁ : ComputableInPolyTime (fun p : γ × α₁ => f₁ p.1 p.2) (encProd eg e₁) ed)
    (h₂ : ComputableInPolyTime (fun p : γ × α₂ => f₂ p.1 p.2) (encProd eg e₂) ed)
    (h₃ : ComputableInPolyTime (fun p : γ × α₃ => f₃ p.1 p.2) (encProd eg e₃) ed)
    (h₄ : ComputableInPolyTime (fun p : γ × α₄ => f₄ p.1 p.2) (encProd eg e₄) ed)
    (h₅ : ComputableInPolyTime (fun p : γ × α₅ => f₅ p.1 p.2) (encProd eg e₅) ed)
    (h₆ : ComputableInPolyTime (fun p : γ × α₆ => f₆ p.1 p.2) (encProd eg e₆) ed)
    (h₇ : ComputableInPolyTime (fun p : γ × α₇ => f₇ p.1 p.2) (encProd eg e₇) ed)
    (h₈ : ComputableInPolyTime (fun p : γ × α₈ => f₈ p.1 p.2) (encProd eg e₈) ed) :
    ComputableInPolyTime
      (fun p : γ × (α₁ ⊕ α₂ ⊕ α₃ ⊕ α₄ ⊕ α₅ ⊕ α₆ ⊕ α₇ ⊕ α₈) =>
        Sum.elim (f₁ p.1) (Sum.elim (f₂ p.1) (Sum.elim (f₃ p.1) (Sum.elim (f₄ p.1)
          (Sum.elim (f₅ p.1) (Sum.elim (f₆ p.1) (Sum.elim (f₇ p.1) (f₈ p.1))))))) p.2)
      (encProd eg (encSum e₁ (encSum e₂ (encSum e₃ (encSum e₄
        (encSum e₅ (encSum e₆ (encSum e₇ e₈)))))))) ed :=
  let g7 := fun g s => Sum.elim (f₇ g) (f₈ g) s
  let g6 := fun g s => Sum.elim (f₆ g) (g7 g) s
  let g5 := fun g s => Sum.elim (f₅ g) (g6 g) s
  let g4 := fun g s => Sum.elim (f₄ g) (g5 g) s
  let g3 := fun g s => Sum.elim (f₃ g) (g4 g) s
  let g2 := fun g s => Sum.elim (f₂ g) (g3 g) s
  ComputableInPolyTime.sumElimSnd (left := f₁) (right := g2) h₁
    (ComputableInPolyTime.sumElimSnd (left := f₂) (right := g3) h₂
      (ComputableInPolyTime.sumElimSnd (left := f₃) (right := g4) h₃
        (ComputableInPolyTime.sumElimSnd (left := f₄) (right := g5) h₄
          (ComputableInPolyTime.sumElimSnd (left := f₅) (right := g6) h₅
            (ComputableInPolyTime.sumElimSnd (left := f₆) (right := g7) h₆
              (ComputableInPolyTime.sumElimSnd (left := f₇) (right := f₈) h₇ h₈))))))

private theorem computable_filterMap {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encProd encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).filterMap (f x)) encIn (encList encB) := by
  have htoList : ComputableInPolyTime
      (fun p : γ × α => (f p.1 p.2).elim ([] : List β) fun b => [b])
      (encProd encIn encA) (encList encB) :=
    ComputableInPolyTime.optionElimWithInput (body := fun (_ : γ × α) (b : β) => [b]) hf
      (ComputableInPolyTime.const []) (by fun_prop)
  refine (ComputableInPolyTime.flatMapWithInput
    (f := fun x a => (f x a).elim ([] : List β) fun b => [b]) hlist htoList).of_enc_eq fun x => ?_
  congr 1
  induction list x with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    cases f x a <;> simp [ih]

private theorem computable_findSome? {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encProd encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).findSome? (f x)) encIn (encOption encB) := by
  have hfind := ComputableInPolyTime.findWithInput (test := fun x a => (f x a).isSome) hlist
    (ComputableInPolyTime.optionIsSome hf)
  refine (ComputableInPolyTime.optionElimWithInput (body := f) hfind
    (ComputableInPolyTime.const none) hf).of_enc_eq fun x => ?_
  congr 1
  induction list x with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, List.findSome?_cons]
    cases hfa : f x a <;> simp [hfa, ih]

/-- Shared lookup-and-3-phase-dispatch combinator used by `issueDecide`, `spendRefund`,
`deliverIssue`, and `deliverSpend`. -/
private theorem computable_act_entryDispatch {γ E A₁ A₂ A₃ : Type}
    {encG : γ ↪ List Bool} {encE : E ↪ List Bool}
    {e₁ : A₁ ↪ List Bool} {e₂ : A₂ ↪ List Bool} {e₃ : A₃ ↪ List Bool} {n : ℕ}
    {getSt : γ → ACTState n} {getList : γ → List E} {getIdx : γ → ℕ}
    {getCl : E → Fin (n + 1)} {toSum : E → A₁ ⊕ A₂ ⊕ A₃}
    {f₁ : (γ × Fin (n + 1)) × A₁ → ACTState n}
    {f₂ : (γ × Fin (n + 1)) × A₂ → ACTState n}
    {f₃ : (γ × Fin (n + 1)) × A₃ → ACTState n}
    (hSt : ComputableInPolyTime getSt encG (encACTState n))
    (hList : ComputableInPolyTime getList encG (encList encE))
    (hIdx : ComputableInPolyTime getIdx encG encNat)
    (hCl : ComputableInPolyTime getCl encE (encFinEnum (Fin (n + 1))))
    (hSum : ComputableInPolyTime toSum encE (encSum e₁ (encSum e₂ e₃)))
    (h₁ : ComputableInPolyTime f₁
      (encProd (encProd encG (encFinEnum (Fin (n + 1)))) e₁) (encACTState n))
    (h₂ : ComputableInPolyTime f₂
      (encProd (encProd encG (encFinEnum (Fin (n + 1)))) e₂) (encACTState n))
    (h₃ : ComputableInPolyTime f₃
      (encProd (encProd encG (encFinEnum (Fin (n + 1)))) e₃) (encACTState n)) :
    ComputableInPolyTime (fun p : γ =>
      match (getList p)[getIdx p]? with
      | none => getSt p
      | some e => Sum.elim (fun a => f₁ ((p, getCl e), a))
          (Sum.elim (fun b => f₂ ((p, getCl e), b))
            (fun c => f₃ ((p, getCl e), c))) (toSum e))
      encG (encACTState n) := by
  have hun : ComputableInPolyTime (fun r : γ × E => ((r.1, getCl r.2), toSum r.2))
      (encProd encG encE)
      (encProd (encProd encG (encFinEnum (Fin (n + 1)))) (encSum e₁ (encSum e₂ e₃))) :=
    ((ComputableInPolyTime.fst _ _).prod (hCl.comp (ComputableInPolyTime.snd _ _))).prod
      (hSum.comp (ComputableInPolyTime.snd _ _))
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (p : γ) (e : E) =>
      Sum.elim (fun a => f₁ ((p, getCl e), a))
        (Sum.elim (fun b => f₂ ((p, getCl e), b)) (fun c => f₃ ((p, getCl e), c))) (toSum e))
    (computable_actGet?_bin hList hIdx) hSt
    ((computable_sum3 h₁ h₂ h₃).comp hun)).of_enc_eq fun p => ?_
  cases (getList p)[getIdx p]? <;> rfl

/-- Shared client-gated polling combinator unifying `pollIssue` and `pollSpend`. -/
private theorem computable_act_poll {n : ℕ} {E A₁ A₂ R : Type}
    {encE : E ↪ List Bool} {e₁ : A₁ ↪ List Bool} {e₂ : A₂ ↪ List Bool} {eR : R ↪ List Bool}
    {getList : ACTState n → List E} {getCl : E → Fin (n + 1)} {toSum : E → A₁ ⊕ A₂ ⊕ R}
    {mkOut : R → ACTOutput n}
    (hList : ComputableInPolyTime getList (encACTState n) (encList encE))
    (hCl : ComputableInPolyTime getCl encE (encFinEnum (Fin (n + 1))))
    (hSum : ComputableInPolyTime toSum encE (encSum e₁ (encSum e₂ eR)))
    (hOut : ComputableInPolyTime mkOut eR (actInputPort n).reply) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × ℕ =>
        (if q.1.1 = 0 then none
          else match (getList q.1.2)[q.2]? with
            | none => none
            | some e => Sum.elim (fun _ => none) (Sum.elim (fun _ => none)
                fun r => if getCl e == q.1.1 then some (mkOut r) else none) (toSum e),
          q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat
  let encBase := encProd (encFinEnum (Fin (n + 1))) (encFinEnum (Fin (n + 1)))
  have hget : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × ℕ =>
      (getList q.1.2)[q.2]?) encQ (encOption encE) :=
    computable_actGet?_bin (hList.comp (by fun_prop)) (by fun_prop)
  have hun : ComputableInPolyTime (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × E =>
      ((getCl r.2, r.1.1.1), toSum r.2))
      (encProd encQ encE) (encProd encBase (encSum e₁ (encSum e₂ eR))) :=
    ((hCl.comp (by fun_prop)).prod (by fun_prop)).prod (hSum.comp (by fun_prop))
  have hcond : ComputableInPolyTime (fun p : (Fin (n + 1) × Fin (n + 1)) × R =>
      decide ((p.1.1 == p.1.2) = true)) (encProd encBase eR) encBool :=
    (by fun_prop : ComputableInPolyTime (fun p : (Fin (n + 1) × Fin (n + 1)) × R =>
      p.1.1 == p.1.2) (encProd encBase eR) encBool).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hfin := ComputableInPolyTime.ite_decide hcond
    ((ComputableInPolyTime.optionSome _).comp (hOut.comp (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.const (encOut := (actPartyPort n).reply) none)
  have hsome : ComputableInPolyTime (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × E =>
      Sum.elim (fun _ => none) (Sum.elim (fun _ => none)
        fun v => if getCl r.2 == r.1.1.1 then some (mkOut v) else none) (toSum r.2))
      (encProd encQ encE) (actPartyPort n).reply :=
    ((computable_sum3 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none) hfin).comp hun).of_enc_eq fun _ => rfl
  have hpol := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × ℕ) (e : E) =>
      Sum.elim (fun _ => none) (Sum.elim (fun _ => none)
        fun v => if getCl e == q.1.1 then some (mkOut v) else none) (toSum e))
    hget (ComputableInPolyTime.const (encOut := (actPartyPort n).reply) none) hsome
  have hz : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × ℕ =>
      decide (q.1.1 = 0)) encQ encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i = 0))).comp (by fun_prop)
  have hstQ : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × ℕ => q.1.2)
      encQ (encACTState n) := by fun_prop
  refine ((ComputableInPolyTime.ite_decide hz
    (ComputableInPolyTime.const (encOut := (actPartyPort n).reply) none) hpol).prod
    hstQ).of_enc_eq fun q => ?_
  by_cases hi : q.1.1 = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]; cases (getList q.1.2)[q.2]? <;> rfl

/-! ### Views, transitions, and `fact_isPPT` -/

private theorem computable_unpackIssueZip (n : ℕ) :
    ComputableInPolyTime (fun p : ACTState n × (ACTIssueEntry n × ℕ) =>
        ((p.2.1.client, p.2.2), issuePhaseEquiv p.2.1.phase))
      (encProd (encACTState n) (encProd (encACTIssueEntry n) encUnary))
      (encProd (encProd (encFinEnum (Fin (n + 1))) encNat) encIssuePhaseSum) := by
  fun_prop

private theorem computable_unpackSpendZip (n : ℕ) :
    ComputableInPolyTime (fun p : ACTState n × (ACTSpendEntry n × ℕ) =>
        (p.2.2, spendPhaseEquiv p.2.1.phase))
      (encProd (encACTState n) (encProd (encACTSpendEntry n) encUnary))
      (encProd encNat encSpendPhaseSum) := by
  fun_prop

@[local fun_prop]
private theorem computable_actOpenIssueViews (n : ℕ) :
    ComputableInPolyTime (ACTState.openIssueViews (n := n))
      (encACTState n) (encList (encACTIssueView n)) := by
  let encCtx := encProd (encFinEnum (Fin (n + 1))) encNat
  have h1 : ComputableInPolyTime (fun q : (Fin (n + 1) × ℕ) × (List Bool × ℕ) =>
      some ({ reqId := q.1.2, client := q.1.1, ctx := q.2.1, amt := q.2.2,
              decision := none } : ACTIssueView n))
      (encProd encCtx (encProd encBits encNat)) (encOption (encACTIssueView n)) := by fun_prop
  have h2 : ComputableInPolyTime (fun q : (Fin (n + 1) × ℕ) × (Bool × List Bool × ℕ) =>
      some ({ reqId := q.1.2, client := q.1.1, ctx := q.2.2.1, amt := q.2.2.2,
              decision := some q.2.1 } : ACTIssueView n))
      (encProd encCtx (encProd encBool (encProd encBits encNat)))
      (encOption (encACTIssueView n)) := by fun_prop
  have hbody : ComputableInPolyTime (fun p : ACTState n × (ACTIssueEntry n × ℕ) =>
      match p.2.1.phase with
      | .pending ctx amt =>
        some { reqId := p.2.2, client := p.2.1.client, ctx, amt, decision := none }
      | .decided acc ctx amt =>
        some { reqId := p.2.2, client := p.2.1.client, ctx, amt, decision := some acc }
      | .finalized _ => none)
      (encProd (encACTState n) (encProd (encACTIssueEntry n) encUnary))
      (encOption (encACTIssueView n)) :=
    ((computable_sum3 h1 h2 (ComputableInPolyTime.const none)).comp
      (computable_unpackIssueZip n)).of_enc_eq fun ⟨_, ⟨⟨ph, _⟩, _⟩⟩ => by cases ph <;> rfl
  exact computable_filterMap (by fun_prop) hbody

@[local fun_prop]
private theorem computable_actOpenSpendViews (n : ℕ) :
    ComputableInPolyTime (ACTState.openSpendViews (n := n))
      (encACTState n) (encList encACTSpendView) := by
  have h1 : ComputableInPolyTime (fun q : ℕ × (ℕ × List Bool × ℕ) =>
      some ({ sid := q.1, ctx := q.2.2.1, debit := q.2.2.2, decision := none } : ACTSpendView))
      (encProd encNat (encProd encNat (encProd encBits encNat)))
      (encOption encACTSpendView) := by fun_prop
  have h2 : ComputableInPolyTime (fun q : ℕ × (Option ℕ × ℕ × List Bool × ℕ) =>
      some ({ sid := q.1, ctx := q.2.2.2.1, debit := q.2.2.2.2,
              decision := some q.2.1 } : ACTSpendView))
      (encProd encNat (encProd (encOption encNat) (encProd encNat (encProd encBits encNat))))
      (encOption encACTSpendView) := by fun_prop
  have hbody : ComputableInPolyTime (fun p : ACTState n × (ACTSpendEntry n × ℕ) =>
      match p.2.1.phase with
      | .pending _ ctx debit => some { sid := p.2.2, ctx, debit, decision := none }
      | .decided r? _ ctx debit => some { sid := p.2.2, ctx, debit, decision := some r? }
      | .finalized _ => none)
      (encProd (encACTState n) (encProd (encACTSpendEntry n) encUnary))
      (encOption encACTSpendView) :=
    ((computable_sum3 h1 h2 (ComputableInPolyTime.const none)).comp
      (computable_unpackSpendZip n)).of_enc_eq fun ⟨_, ⟨⟨ph, _⟩, _⟩⟩ => by cases ph <;> rfl
  exact computable_filterMap (by fun_prop) hbody

private theorem computable_actNextPending {n : ℕ} {E Ctx A₁ A₂ A₃ : Type}
    {encE : E ↪ List Bool} {encCtx : Ctx ↪ List Bool}
    {e₁ : A₁ ↪ List Bool} {e₂ : A₂ ↪ List Bool} {e₃ : A₃ ↪ List Bool}
    {getList : ACTState n → List E}
    {unpack : ACTState n × (E × ℕ) → Ctx × (A₁ ⊕ A₂ ⊕ A₃)}
    {mkOut : Ctx × A₁ → Option (ACTOutput n)}
    (hList : ComputableInPolyTime getList (encACTState n) (encList encE))
    (hUnpack : ComputableInPolyTime unpack (encProd (encACTState n) (encProd encE encUnary))
      (encProd encCtx (encSum e₁ (encSum e₂ e₃))))
    (h1 : ComputableInPolyTime mkOut (encProd encCtx e₁) (actPartyPort n).reply) :
    ComputableInPolyTime (fun s : ACTState n =>
        (getList s).zipIdx.findSome? fun p =>
          Sum.elim (fun a => mkOut ((unpack (s, p)).1, a))
            (Sum.elim (fun _ => none) (fun _ => none)) (unpack (s, p)).2)
      (encACTState n) (actPartyPort n).reply :=
  computable_findSome? ((ComputableInPolyTime.zipIdx encE).comp hList)
    ((computable_sum3 h1 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none)).comp hUnpack)

@[local fun_prop]
private theorem computable_actNextPendingIssue (n : ℕ) :
    ComputableInPolyTime (ACTState.nextPendingIssue (n := n))
      (encACTState n) (actPartyPort n).reply := by
  refine (computable_actNextPending (getList := ACTState.issueReqs)
    (hList := by fun_prop) (hUnpack := computable_unpackIssueZip n)
    (mkOut := fun q => some (ACTOutput.pendingIssue q.1.2 q.1.1 q.2.1 q.2.2))
    (by fun_prop)).of_enc_eq fun s => ?_
  congr 1
  refine congrArg (List.findSome? · s.issueReqs.zipIdx) (funext fun ⟨⟨ph, _⟩, _⟩ => ?_)
  cases ph <;> rfl

@[local fun_prop]
private theorem computable_actNextPendingSpend (n : ℕ) :
    ComputableInPolyTime (ACTState.nextPendingSpend (n := n))
      (encACTState n) (actPartyPort n).reply := by
  refine (computable_actNextPending (getList := ACTState.spendReqs)
    (hList := by fun_prop) (hUnpack := computable_unpackSpendZip n)
    (mkOut := fun q => some (ACTOutput.pendingSpend (n := n) q.1 q.2.2.1 q.2.2.2))
    (by fun_prop)).of_enc_eq fun s => ?_
  congr 1
  refine congrArg (List.findSome? · s.spendReqs.zipIdx) (funext fun ⟨⟨ph, _⟩, _⟩ => ?_)
  cases ph <;> rfl

private theorem computable_act_issueReq (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        factOnInput maxCredit ctxBound q.1.1 (.issueReq q.2.1 q.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encBits encNat))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ :=
    encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encBits encNat)
  have hok : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
      decide (q.1.1 ≠ 0 ∧ q.2.1.length ≤ ctxBound q.1.2.secParam ∧
        1 ≤ q.2.2 ∧ q.2.2 < maxCredit q.1.2.secParam)) encQ encBool := by
    have hne : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        decide (q.1.1 ≠ 0)) encQ encBool :=
      (ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i ≠ 0))).comp (by fun_prop)
    have hc : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        decide (q.1.1 ≠ 0) && (decide (q.2.1.length ≤ ctxBound q.1.2.secParam) &&
          (decide (1 ≤ q.2.2) && decide (q.2.2 < maxCredit q.1.2.secParam)))) encQ encBool := by
      fun_prop
    exact hc.of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]))
  have hacc : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
      (some (ACTOutput.issueId (n := n) q.1.2.issueReqs.length),
        ({ q.1.2 with issueReqs := q.1.2.issueReqs ++ [⟨.pending q.2.1 q.2.2, q.1.1⟩] } :
          ACTState n))) encQ (encProd (actPartyPort n).reply (encACTState n)) := by fun_prop
  have hnoop : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
      ((none : Option (ACTOutput n)), q.1.2)) encQ
      (encProd (actPartyPort n).reply (encACTState n)) := by fun_prop
  refine (ComputableInPolyTime.ite_decide hok hacc hnoop).of_enc_eq fun q => ?_
  dsimp only [factOnInput]
  by_cases hi : q.1.1 = 0
  · simp [hi]
  · simp only [hi, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    by_cases hc : q.2.1.length ≤ ctxBound q.1.2.secParam <;>
      by_cases ha : 1 ≤ q.2.2 ∧ q.2.2 < maxCredit q.1.2.secParam <;> simp [hc, ha]

private theorem computable_act_spendReq (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        factOnInput maxCredit ctxBound q.1.1 (.spendReq q.2.1 q.2.2.1 q.2.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat (encProd encBits encNat)))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (encProd encNat (encProd encBits encNat))
  have hne : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
      decide (q.1.1 ≠ 0)) encQ encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i ≠ 0))).comp (by fun_prop)
  have hcan := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ)) (note : ACTNote n) =>
      note.canSpend (maxCredit q.1.2.secParam) q.2.2.2)
    (by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        q.1.2.noteOf q.1.1 q.2.1 q.2.2.1) encQ (encOption (encACTNote n)))
    (ComputableInPolyTime.const false) (by fun_prop)
  have hok : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
      decide ((decide (q.1.1 ≠ 0) && decide (q.2.2.1.length ≤ ctxBound q.1.2.secParam) &&
        (q.1.2.noteOf q.1.1 q.2.1 q.2.2.1).elim false fun note =>
          note.canSpend (maxCredit q.1.2.secParam) q.2.2.2) = true)) encQ encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        decide (q.1.1 ≠ 0) && decide (q.2.2.1.length ≤ ctxBound q.1.2.secParam) &&
          (q.1.2.noteOf q.1.1 q.2.1 q.2.2.1).elim false fun note =>
            note.canSpend (maxCredit q.1.2.secParam) q.2.2.2) encQ encBool).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hacc : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
      (some (ACTOutput.spendId (n := n) q.1.2.spendReqs.length),
        ({ q.1.2 with spendReqs := q.1.2.spendReqs ++ [⟨.pending q.2.1 q.2.2.1 q.2.2.2, q.1.1⟩] } :
          ACTState n))) encQ (encProd (actPartyPort n).reply (encACTState n)) := by fun_prop
  have hnoop : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
      ((none : Option (ACTOutput n)), q.1.2)) encQ
      (encProd (actPartyPort n).reply (encACTState n)) := by fun_prop
  refine (ComputableInPolyTime.ite_decide hok hacc hnoop).of_enc_eq fun q => ?_
  dsimp only [factOnInput]
  by_cases hi : q.1.1 = 0
  · simp [hi]
  · by_cases hc : q.2.2.1.length ≤ ctxBound q.1.2.secParam
    · simp only [hi, hc, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
      cases hq : q.1.2.noteOf q.1.1 q.2.1 q.2.2.1 with
      | none => simp
      | some note => by_cases hcs : note.canSpend (maxCredit q.1.2.secParam) q.2.2.2 <;> simp [hcs]
    · simp [hi, hc]

private theorem computable_act_pollIssue (n : ℕ) {maxCredit ctxBound : ℕ → ℕ} :
    ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × ℕ =>
        factOnInput maxCredit ctxBound q.1.1 (.pollIssue q.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) := by
  refine (computable_act_poll (n := n) (getList := ACTState.issueReqs)
    (getCl := ACTIssueEntry.client) (toSum := fun e => issuePhaseEquiv e.phase)
    (mkOut := ACTOutput.issueResult) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)).of_enc_eq fun q => ?_
  dsimp only [factOnInput]
  by_cases hi : q.1.1 = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    cases q.1.2.issueReqs[q.2]? with
    | none => rfl
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ | decided _ _ _ => rfl
      | finalized _ =>
        dsimp only [issuePhaseEquiv, Equiv.coe_fn_mk, Sum.elim_inr]; split_ifs <;> rfl

private theorem computable_act_pollSpend (n : ℕ) {maxCredit ctxBound : ℕ → ℕ} :
    ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × ℕ =>
        factOnInput maxCredit ctxBound q.1.1 (.pollSpend q.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) := by
  refine (computable_act_poll (n := n) (getList := ACTState.spendReqs)
    (getCl := ACTSpendEntry.client) (toSum := fun e => spendPhaseEquiv e.phase)
    (mkOut := ACTOutput.spendResult) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)).of_enc_eq fun q => ?_
  dsimp only [factOnInput]
  by_cases hi : q.1.1 = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    cases q.1.2.spendReqs[q.2]? with
    | none => rfl
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ _ | decided _ _ _ _ => rfl
      | finalized _ =>
        dsimp only [spendPhaseEquiv, Equiv.coe_fn_mk, Sum.elim_inr]; split_ifs <;> rfl

private theorem computable_act_issueDecide (n : ℕ) {maxCredit ctxBound : ℕ → ℕ} :
    ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Bool) =>
        factOnInput maxCredit ctxBound q.1.1 (.issueDecide q.2.1 q.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encNat encBool))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ :=
    encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encNat encBool)
  have hupd := computable_act_entryDispatch (n := n) (encG := encQ)
    (getSt := fun q => q.1.2) (getList := fun q => q.1.2.issueReqs) (getIdx := fun q => q.2.1)
    (getCl := ACTIssueEntry.client) (toSum := fun e => issuePhaseEquiv e.phase)
    (f₁ := fun p =>
      let e' : ACTIssueEntry n := ⟨.decided p.1.1.2.2 p.2.1 p.2.2, p.1.2⟩
      { p.1.1.1.2 with issueReqs := p.1.1.1.2.issueReqs.set p.1.1.2.1 e' })
    (f₂ := fun p => p.1.1.1.2) (f₃ := fun p => p.1.1.1.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hz : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Bool) =>
      decide (q.1.1 = 0)) encQ encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i = 0))).comp (by fun_prop)
  have hstQ : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Bool) => q.1.2)
      encQ (encACTState n) := by fun_prop
  refine ((ComputableInPolyTime.const (encOut := (actPartyPort n).reply) none).prod
    (ComputableInPolyTime.ite_decide hz hupd hstQ)).of_enc_eq fun q => ?_
  dsimp only [factOnInput]
  by_cases hi : q.1.1 = 0
  · simp only [hi, ↓reduceIte]
    cases q.1.2.issueReqs[q.2.1]? with
    | none => rfl
    | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl
  · simp [hi]

private theorem computable_act_spendRefund (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) =>
        factOnInput maxCredit ctxBound q.1.1 (.spendRefund q.2.1 q.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat (encOption encNat)))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (encProd encNat (encOption encNat))
  have hupd := computable_act_entryDispatch (n := n) (encG := encQ)
    (getSt := fun q => q.1.2) (getList := fun q => q.1.2.spendReqs) (getIdx := fun q => q.2.1)
    (getCl := ACTSpendEntry.client) (toSum := fun e => spendPhaseEquiv e.phase)
    (f₁ := fun p =>
      let e' : ACTSpendEntry n := ⟨.decided p.1.1.2.2 p.2.1 p.2.2.1 p.2.2.2, p.1.2⟩
      { p.1.1.1.2 with spendReqs := p.1.1.1.2.spendReqs.set p.1.1.2.1 e' })
    (f₂ := fun p => p.1.1.1.2) (f₃ := fun p => p.1.1.1.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hok := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) (r : ℕ) =>
      decide (r < maxCredit q.1.2.secParam))
    (by fun_prop : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) =>
      q.2.2) encQ (encOption encNat))
    (ComputableInPolyTime.const true) (by fun_prop)
  have hz : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) =>
      decide (q.1.1 = 0)) encQ encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i = 0))).comp (by fun_prop)
  have hguard : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) =>
      decide ((decide (q.1.1 = 0) &&
        (q.2.2.elim true fun r => decide (r < maxCredit q.1.2.secParam))) = true)) encQ encBool :=
    (ComputableInPolyTime.bool_and' hz hok).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hstQ : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) => q.1.2)
      encQ (encACTState n) := by fun_prop
  refine ((ComputableInPolyTime.const (encOut := (actPartyPort n).reply) none).prod
    (ComputableInPolyTime.ite_decide hguard hupd hstQ)).of_enc_eq fun q => ?_
  dsimp only [factOnInput]
  by_cases hi : q.1.1 = 0
  · simp only [hi, decide_true, Bool.true_and, ↓reduceIte]
    cases hr : q.2.2 with
    | none =>
      simp only [Option.elim_none, ↓reduceIte]
      cases q.1.2.spendReqs[q.2.1]? with
      | none => rfl
      | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl
    | some r =>
      by_cases hc : r < maxCredit q.1.2.secParam
      · simp only [hc, decide_true, Option.elim_some, ↓reduceIte]
        cases q.1.2.spendReqs[q.2.1]? with
        | none => rfl
        | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl
      · simp [hc]
  · simp [hi]

private theorem computable_act_issuerPoll (n : ℕ) {view : ACTState n → Option (ACTOutput n)}
    (hview : ComputableInPolyTime view (encACTState n) (actPartyPort n).reply) :
    ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × Unit =>
        (if q.1.1 = 0 then view q.1.2 else none, q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encUnit)
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encUnit
  have hz : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × Unit =>
      decide (q.1.1 = 0)) encQ encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i = 0))).comp (by fun_prop)
  exact (ComputableInPolyTime.ite_decide hz (hview.comp (by fun_prop))
    (ComputableInPolyTime.const (encOut := (actPartyPort n).reply) none)).prod (by fun_prop)

private theorem computable_factOnInput (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime (fun p : (Fin (n + 1) × ACTInput) × ACTState n =>
        factOnInput maxCredit ctxBound p.1.1 p.1.2 p.2)
      (encProd (actPartyPort n).query (encACTState n))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encU := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encUnit
  let encRes := encProd (actPartyPort n).reply (encACTState n)
  have hun : ComputableInPolyTime (fun p : (Fin (n + 1) × ACTInput) × ACTState n =>
        ((p.1.1, p.2), actInputEquiv p.1.2))
      (encProd (actPartyPort n).query (encACTState n))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encACTInSum) :=
    (((ComputableInPolyTime.fst (encFinEnum (Fin (n + 1))) (actInputPort n).query).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
      (((ComputableInPolyTime.snd (encFinEnum (Fin (n + 1))) (actInputPort n).query).comp
        (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl)
  have hpi : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × Unit =>
      factOnInput maxCredit ctxBound q.1.1 .pollPendingIssue q.1.2) encU encRes :=
    (computable_act_issuerPoll n (computable_actNextPendingIssue n)).of_enc_eq fun q => by
      dsimp only [factOnInput]; by_cases hi : q.1.1 = 0 <;> (simp only [hi, ↓reduceIte]; rfl)
  have hps : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × Unit =>
      factOnInput maxCredit ctxBound q.1.1 .pollPendingSpend q.1.2) encU encRes :=
    (computable_act_issuerPoll n (computable_actNextPendingSpend n)).of_enc_eq fun q => by
      dsimp only [factOnInput]; by_cases hi : q.1.1 = 0 <;> (simp only [hi, ↓reduceIte]; rfl)
  refine ((computable_act_sum8
    (f₁ := fun b (p : List Bool × ℕ) => factOnInput maxCredit ctxBound b.1 (.issueReq p.1 p.2) b.2)
    (f₂ := fun b (r : ℕ) => factOnInput maxCredit ctxBound b.1 (.pollIssue r) b.2)
    (f₃ := fun b (p : ℕ × List Bool × ℕ) =>
      factOnInput maxCredit ctxBound b.1 (.spendReq p.1 p.2.1 p.2.2) b.2)
    (f₄ := fun b (s : ℕ) => factOnInput maxCredit ctxBound b.1 (.pollSpend s) b.2)
    (f₅ := fun b (_ : Unit) => factOnInput maxCredit ctxBound b.1 .pollPendingIssue b.2)
    (f₆ := fun b (p : ℕ × Bool) => factOnInput maxCredit ctxBound b.1 (.issueDecide p.1 p.2) b.2)
    (f₇ := fun b (_ : Unit) => factOnInput maxCredit ctxBound b.1 .pollPendingSpend b.2)
    (f₈ := fun b (p : ℕ × Option ℕ) =>
      factOnInput maxCredit ctxBound b.1 (.spendRefund p.1 p.2) b.2)
    (computable_act_issueReq n hmax hctx) (computable_act_pollIssue n)
    (computable_act_spendReq n hmax hctx) (computable_act_pollSpend n)
    hpi (computable_act_issueDecide n) hps (computable_act_spendRefund n hmax)).comp
      hun).of_enc_eq fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl

private abbrev ACTSpendDecidedArg (n : ℕ) : Type :=
  ((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)

private theorem computable_act_settleIssue (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
        p.1.1.1.settleIssue maxCredit p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
        (encProd encBool (encProd encBits encNat)))
      (encACTState n) := by
  let encD := encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
    (encProd encBool (encProd encBits encNat))
  have hcond : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
        decide ((p.2.1 && decide (1 ≤ p.2.2.2 ∧ p.2.2.2 < maxCredit p.1.1.1.secParam)) = true))
      encD encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
        p.2.1 && (decide (1 ≤ p.2.2.2) && decide (p.2.2.2 < maxCredit p.1.1.1.secParam)))
      encD encBool).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  exact ComputableInPolyTime.ite_decide hcond (by fun_prop) (by fun_prop)

private theorem computable_act_settleSpend (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : ACTSpendDecidedArg n =>
        p.1.1.1.settleSpend maxCredit p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
        (encProd (encOption encNat) (encProd encNat (encProd encBits encNat))))
      (encACTState n) := by
  let encD := encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
    (encProd (encOption encNat) (encProd encNat (encProd encBits encNat)))
  let encR := encProd encD encNat
  let encF := encProd encR (encProd (encACTNote n) encUnary)
  have hrejD : ComputableInPolyTime
      (fun p : ACTSpendDecidedArg n =>
        p.1.1.1.settleSpend maxCredit p.1.1.2 p.1.2 none 0 [] 0) encD (encACTState n) := by
    dsimp only [ACTState.settleSpend]; fun_prop
  have hmaxF : ComputableInPolyTime (fun q : (ACTSpendDecidedArg n × ℕ) × (ACTNote n × ℕ) =>
      maxCredit q.1.1.1.1.1.secParam) encF encNat := by fun_prop
  have hcond : ComputableInPolyTime (fun q : (ACTSpendDecidedArg n × ℕ) × (ACTNote n × ℕ) =>
      decide ((q.2.1.canSpend (maxCredit q.1.1.1.1.1.secParam) q.1.1.2.2.2.2 &&
        decide (q.1.2 < maxCredit q.1.1.1.1.1.secParam)) = true)) encF encBool := by
    refine (?_ : ComputableInPolyTime (fun q : (ACTSpendDecidedArg n × ℕ) × (ACTNote n × ℕ) =>
      q.2.1.canSpend (maxCredit q.1.1.1.1.1.secParam) q.1.1.2.2.2.2 &&
        decide (q.1.2 < maxCredit q.1.1.1.1.1.secParam)) encF encBool).of_enc_eq fun _ => by simp
    exact ComputableInPolyTime.bool_and'
      (computable_actNote_canSpend hmaxF (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.binary_lt' (by fun_prop) hmaxF)
  have hfound : ComputableInPolyTime (fun q : (ACTSpendDecidedArg n × ℕ) × (ACTNote n × ℕ) =>
      let s := q.1.1.1.1.1; let sid := q.1.1.1.1.2; let cl := q.1.1.1.2
      let c := q.1.1.2.2.2.1; let d := q.1.1.2.2.2.2; let r := q.1.2
      if q.2.1.canSpend (maxCredit s.secParam) d && decide (r < maxCredit s.secParam) then
        { s with
          totalGranted := s.totalGranted + r
          totalSpent := s.totalSpent + d
          spendReqs := s.spendReqs.set sid ⟨.finalized (some ⟨2 * sid + 1, r⟩), cl⟩
          notes := s.notes.set q.2.2 ⟨2 * sid + 1, actOwnerOf s.corrupt cl, q.2.1.balance - d,
            r, c⟩ }
      else { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, cl⟩ })
      encF (encACTState n) :=
    ComputableInPolyTime.ite_decide hcond (by fun_prop) (by fun_prop)
  have hsomeR : ComputableInPolyTime (fun q : ACTSpendDecidedArg n × ℕ =>
      q.1.1.1.1.settleSpend maxCredit q.1.1.1.2 q.1.1.2 (some q.2)
        q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) encR (encACTState n) :=
    (ComputableInPolyTime.optionElimWithInput
      (by fun_prop : ComputableInPolyTime (fun q : ACTSpendDecidedArg n × ℕ =>
        findACTNoteIdx q.1.1.1.1.notes q.1.2.2.1
          (actOwnerOf q.1.1.1.1.corrupt q.1.1.2) q.1.2.2.2.1)
        encR (encOption (encProd (encACTNote n) encUnary)))
      (hrejD.comp (ComputableInPolyTime.fst _ _)) hfound).of_enc_eq fun q => by
        simp only [Function.comp_apply, ACTState.settleSpend]
        cases findACTNoteIdx q.1.1.1.1.notes q.1.2.2.1
          (actOwnerOf q.1.1.1.1.corrupt q.1.1.2) q.1.2.2.2.1 <;> rfl
  refine (ComputableInPolyTime.optionElimWithInput
    (by fun_prop : ComputableInPolyTime (fun p : ACTSpendDecidedArg n => p.2.1)
      encD (encOption encNat))
    hrejD hsomeR).of_enc_eq fun p => by cases p.2.1 <;> rfl

private theorem computable_factOnBackdoor (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime (fun p : ACTBackQ × ACTState n => factOnBackdoor maxCredit p.1 p.2)
      (encProd (actBackPort n).query (encACTState n))
      (encProd (actBackPort n).reply (encACTState n)) := by
  let encP := encProd (encACTState n) encNat
  have hI : ComputableInPolyTime (fun p : ACTState n × ℕ =>
      factOnBackdoor maxCredit (.deliverIssue p.2) p.1)
      encP (encProd (actBackPort n).reply (encACTState n)) := by
    have hst := computable_act_entryDispatch (n := n) (encG := encP)
      (getSt := Prod.fst) (getList := fun p => p.1.issueReqs) (getIdx := Prod.snd)
      (getCl := ACTIssueEntry.client) (toSum := fun e => issuePhaseEquiv e.phase)
      (f₁ := fun p => p.1.1.1)
      (f₂ := fun p => p.1.1.1.settleIssue maxCredit p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (f₃ := fun p => p.1.1.1)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (computable_act_settleIssue n hmax) (by fun_prop)
    refine ((ComputableInPolyTime.const (encOut := (actBackPort n).reply) .ack).prod
      hst).of_enc_eq fun p => ?_
    congr 1; dsimp only [factOnBackdoor]
    cases p.1.issueReqs[p.2]? with
    | none => rfl
    | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl
  have hS : ComputableInPolyTime (fun p : ACTState n × ℕ =>
      factOnBackdoor maxCredit (.deliverSpend p.2) p.1)
      encP (encProd (actBackPort n).reply (encACTState n)) := by
    have hst := computable_act_entryDispatch (n := n) (encG := encP)
      (getSt := Prod.fst) (getList := fun p => p.1.spendReqs) (getIdx := Prod.snd)
      (getCl := ACTSpendEntry.client) (toSum := fun e => spendPhaseEquiv e.phase)
      (f₁ := fun p => p.1.1.1)
      (f₂ := fun p => p.1.1.1.settleSpend maxCredit p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (f₃ := fun p => p.1.1.1)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (computable_act_settleSpend n hmax) (by fun_prop)
    refine ((ComputableInPolyTime.const (encOut := (actBackPort n).reply) .ack).prod
      hst).of_enc_eq fun p => ?_
    congr 1; dsimp only [factOnBackdoor]
    cases p.1.spendReqs[p.2]? with
    | none => rfl
    | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl
  have hpoll : ComputableInPolyTime (fun p : ACTState n × Unit =>
      factOnBackdoor maxCredit .poll p.1)
      (encProd (encACTState n) encUnit) (encProd (actBackPort n).reply (encACTState n)) := by
    dsimp only [factOnBackdoor]; fun_prop
  have hswap : ComputableInPolyTime (fun p : ACTBackQ × ACTState n => (p.2, actBackQEquiv p.1))
      (encProd (actBackPort n).query (encACTState n))
      (encProd (encACTState n) (encSum encUnit (encSum encNat encNat))) :=
    (ComputableInPolyTime.snd _ _).prod ((ComputableInPolyTime.fst _ _).of_enc_eq fun _ => rfl)
  refine ((computable_sum3 hpoll hI hS).comp hswap).of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl

/-- Uniform strict-PPT certificate for `fact` given a binary-encoded `maxCredit` (`encNat`, so
exponential credit ranges such as `2 ^ κ` are supported) and a unary-encoded `ctxBound`. The bound
`24 * req.length + 4 * n + 128` caps the increase in encoded state length per activation (not
runtime or reply length); no state-independent reply cap on `ACTBackR.snapshot` is claimed. -/
theorem fact_isPPT (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    (fact n maxCredit ctxBound).IsPPT (actPartyPort n) (actBackPort n) := by
  have hcor : ComputableInPolyTime (id : Finset (Fin (n + 1)) → Finset (Fin (n + 1)))
      (encFinite (Finset (Fin (n + 1)))) (encCorrupt n) := ComputableInPolyTime.of_finite _
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin (n + 1)) => encACTState n { secParam := p.1, corrupt := p.2 })
      (encProd encUnary (encFinite (Finset (Fin (n + 1))))) encBits :=
    (encACTState_mk_polyTime n (ComputableInPolyTime.fst _ _)
      (hcor.comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.const []) (ComputableInPolyTime.const [])
      (ComputableInPolyTime.const [])).of_enc_eq fun _ => rfl
  have hwordIn : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := (actPartyPort n).queryDecoder.decode p.1
        let r := factOnInput maxCredit ctxBound q.1 q.2 ((actStateDecoder n).decode p.2)
        ((actPartyPort n).reply r.1, encACTState n r.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_factOnInput n hmax hctx).comp
      (((actPartyPort n).queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst _ _)).prod ((actStateDecoder n).computableInPolyTime.comp
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  have hwordBack : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := factOnBackdoor maxCredit ((actBackPort n).queryDecoder.decode p.1)
          ((actStateDecoder n).decode p.2)
        ((actBackPort n).reply r.1, encACTState n r.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_factOnBackdoor n hmax).comp
      (((actBackPort n).queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst _ _)).prod ((actStateDecoder n).computableInPolyTime.comp
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  refine ⟨{
    stateCodec := actStateCodec n
    init := hinit.isPPTOn.congr fun _ => by
      simp only [fact, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]; rfl
    onInput := hwordIn.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fact, StateT.run, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]; rfl
    onBackdoor := hwordBack.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fact, StateT.run, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]; rfl
    normalize := (actStateDecoder n).computableInPolyTime.of_enc_eq fun _ => rfl
    growth := fun req => 24 * req.length + 4 * n + 128
    growth_poly := PolyBounded.of_forall_le (4 * n + 152) 1 fun w => by
      simp only [pow_one, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    preserve_onInput := fact_preserve_onInput n maxCredit ctxBound
    preserve_onBackdoor := fact_preserve_onBackdoor n maxCredit ctxBound }⟩

end Cslib.Crypto.Protocols.UC
