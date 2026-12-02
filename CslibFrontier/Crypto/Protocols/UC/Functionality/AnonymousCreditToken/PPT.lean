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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.BinarySize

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

* `Cslib.Crypto.Protocols.UC.actInputPort`, `Cslib.Crypto.Protocols.UC.actPartyPort`,
  `Cslib.Crypto.Protocols.UC.actBackPort`: total binary `WordPort` presentations.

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

private def actFinDec (n : ℕ) : Decoder (encFinEnum (Fin (n + 1))) where
  decode w := ⟨Decoder.unary.decode w % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  decode_enc i := Fin.ext (by
    change Decoder.unary.decode (encFinEnum (Fin (n + 1)) i) % (n + 1) = i.val
    rw [encFinEnum_fin_apply, Decoder.unary.decode_enc i.val]
    exact Nat.mod_eq_of_lt i.isLt)
  computable :=
    ((ComputableInPolyTime.unary_finMod (Nat.succ_pos n) (encFinEnum (Fin (n + 1)))).comp
      Decoder.unary.computableInPolyTime).exists_degree

private enc_structure encACTSpendResult : ACTSpendResult where
  noteId : encNat,
  refund : encNat

private def actSpendResultDecoder : Decoder encACTSpendResult :=
  (Decoder.pair Decoder.nat Decoder.nat).map
    (fun t => ⟨t.1, t.2⟩) (fun r => (r.noteId, r.refund)) (fun _ => rfl) (fun _ => rfl)

private abbrev ACTInSum : Type :=
  (List Bool × ℕ) ⊕ ℕ ⊕ (ℕ × List Bool × ℕ) ⊕ ℕ ⊕ Unit ⊕ (ℕ × Bool) ⊕ Unit ⊕ (ℕ × Option ℕ)

private def actInputEquiv : ACTInput ≃ ACTInSum where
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

private abbrev ACTOutSum (n : ℕ) : Type :=
  ℕ ⊕ Option ℕ ⊕ ℕ ⊕ Option ACTSpendResult ⊕
    (ℕ × Fin (n + 1) × List Bool × ℕ) ⊕ (ℕ × List Bool × ℕ)

private def actOutputEquiv (n : ℕ) : ACTOutput n ≃ ACTOutSum n where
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

private def actBackQEquiv : ACTBackQ ≃ Unit ⊕ ℕ ⊕ ℕ where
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

private enc_structure encACTIssueView (n : ℕ) : ACTIssueView n where
  reqId : encNat,
  client : (encFinEnum (Fin (n + 1))),
  ctx : encBits,
  amt : encNat,
  decision : (encOption encBool)

private enc_structure encACTSpendView : ACTSpendView where
  sid : encNat,
  ctx : encBits,
  debit : encNat,
  decision : (encOption (encOption encNat))

private def actIssueViewDecoder (n : ℕ) : Decoder (encACTIssueView n) :=
  (Decoder.pair Decoder.nat (Decoder.pair (actFinDec n)
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat (Decoder.option Decoder.bool))))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩)
    (fun v => (v.reqId, v.client, v.ctx, v.amt, v.decision))
    (fun _ => rfl) (fun _ => rfl)

private def actSpendViewDecoder : Decoder encACTSpendView :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.nat (Decoder.option (Decoder.option Decoder.nat))))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩)
    (fun v => (v.sid, v.ctx, v.debit, v.decision))
    (fun _ => rfl) (fun _ => rfl)

private def actBackREquiv (n : ℕ) :
    ACTBackR n ≃ (List (ACTIssueView n) × List ACTSpendView) ⊕ Unit where
  toFun
    | .snapshot i s => .inl (i, s)
    | .ack => .inr ()
  invFun
    | .inl (i, s) => .snapshot i s
    | .inr () => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl

private def encACTInSum : ACTInSum ↪ List Bool :=
  let eBN := encProd encBits encNat
  encSum eBN (encSum encNat (encSum (encProd encNat eBN) (encSum encNat
    (encSum encUnit (encSum (encProd encNat encBool)
      (encSum encUnit (encProd encNat (encOption encNat))))))))

private def encACTOutSum (n : ℕ) : ACTOutSum n ↪ List Bool :=
  let eBN := encProd encBits encNat
  encSum encNat (encSum (encOption encNat) (encSum encNat (encSum (encOption encACTSpendResult)
    (encSum (encProd encNat (encProd (encFinEnum (Fin (n + 1))) eBN)) (encProd encNat eBN)))))

/-- Total binary word port for `ACTInput` / `ACTOutput n`, using binary `encNat` for all credit
amounts and handles. -/
def actInputPort (n : ℕ) : WordPort ACTInput (ACTOutput n) :=
  let dBN := Decoder.pair Decoder.bits Decoder.nat
  let decIn : Decoder encACTInSum :=
    Decoder.sum dBN (Decoder.sum Decoder.nat (Decoder.sum (Decoder.pair Decoder.nat dBN)
      (Decoder.sum Decoder.nat (Decoder.sum Decoder.unit
        (Decoder.sum (Decoder.pair Decoder.nat Decoder.bool)
          (Decoder.sum Decoder.unit (Decoder.pair Decoder.nat (Decoder.option Decoder.nat))))))))
  let decOut : Decoder (encACTOutSum n) :=
    Decoder.sum Decoder.nat (Decoder.sum (Decoder.option Decoder.nat) (Decoder.sum Decoder.nat
      (Decoder.sum (Decoder.option actSpendResultDecoder)
        (Decoder.sum (Decoder.pair Decoder.nat (Decoder.pair (actFinDec n) dBN))
          (Decoder.pair Decoder.nat dBN)))))
  { query := actInputEquiv.toEmbedding.trans encACTInSum
    queryDecoder := decIn.mapEquiv actInputEquiv
    reply := (actOutputEquiv n).toEmbedding.trans (encACTOutSum n)
    replyDecoder := decOut.mapEquiv (actOutputEquiv n) }

/-- Total binary party word port for `(n + 1)`-party `fact`. -/
abbrev actPartyPort (n : ℕ) : WordPort (Fin (n + 1) × ACTInput) (Option (ACTOutput n)) :=
  WordPort.party (actInputPort n)

/-- Total binary backdoor word port for `(n + 1)`-party `fact`. -/
def actBackPort (n : ℕ) : WordPort ACTBackQ (ACTBackR n) :=
  let encQ := encSum encUnit (encSum encNat encNat)
  let decQ := Decoder.sum Decoder.unit (Decoder.sum Decoder.nat Decoder.nat)
  let encR := encSum (encProd (encList (encACTIssueView n)) (encList encACTSpendView)) encUnit
  let decR := Decoder.sum
    (Decoder.pair (Decoder.list (actIssueViewDecoder n)) (Decoder.list actSpendViewDecoder))
    Decoder.unit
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

private def issuePhaseDecoder : Decoder encIssuePhase :=
  let dBN := Decoder.pair Decoder.bits Decoder.nat
  (Decoder.sum dBN (Decoder.sum (Decoder.pair Decoder.bool dBN)
    (Decoder.option Decoder.nat))).mapEquiv issuePhaseEquiv

private def spendPhaseDecoder : Decoder encSpendPhase :=
  let dNBN := Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.nat)
  (Decoder.sum dNBN (Decoder.sum (Decoder.pair (Decoder.option Decoder.nat) dNBN)
    (Decoder.option actSpendResultDecoder))).mapEquiv spendPhaseEquiv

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
  (Decoder.pair issuePhaseDecoder (actFinDec n)).map
    (fun t => ⟨t.1, t.2⟩) (fun e => (e.phase, e.client)) (fun _ => rfl) (fun _ => rfl)

private def spendEntryDecoder (n : ℕ) : Decoder (encACTSpendEntry n) :=
  (Decoder.pair spendPhaseDecoder (actFinDec n)).map
    (fun t => ⟨t.1, t.2⟩) (fun e => (e.phase, e.client)) (fun _ => rfl) (fun _ => rfl)

private def actNoteDecoder (n : ℕ) : Decoder (encACTNote n) :=
  (Decoder.pair Decoder.nat (Decoder.pair (Decoder.option (actFinDec n))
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
  simp [encACTState_apply, length_encCorrupt]
  omega

private theorem length_encList_snoc {α : Type} (enc : α ↪ List Bool) (l : List α) (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + (2 * (enc x).length + 1) := by
  simp only [length_encList, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

private theorem length_encList_set_le {α : Type} (enc : α ↪ List Bool) (l : List α) (h : ℕ)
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

private theorem length_encNat_add_le (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_add_le a b

private theorem length_encNat_add_sub_le (a b c : ℕ) :
    (encNat (a + b - c)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  have h1 := length_encNat_add_le a b
  have h2 : (encNat (a + b - c)).length ≤ (encNat (a + b)).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le (a + b) c)
  omega

private theorem length_encNat_double_succ_le (k : ℕ) :
    (encNat (2 * k + 1)).length ≤ (encNat k).length + 1 := by
  have h1 : (2 * k + 1).size ≤ k.size + 1 := Nat.size_le.2 (by
    have hk := Nat.lt_size_self k
    rw [Nat.pow_succ]
    omega)
  simpa only [encNat_apply, Nat.size_eq_bits_len] using h1

private theorem length_encNat_double_le (k : ℕ) :
    (encNat (2 * k)).length ≤ (encNat k).length + 1 := by
  have hle : (encNat (2 * k)).length ≤ (encNat (2 * k + 1)).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (Nat.le_succ (2 * k))
  exact hle.trans (length_encNat_double_succ_le k)

private theorem length_encACTNote {n : ℕ} (e : ACTNote n) :
    (encACTNote n e).length =
      2 * (encNat e.id).length +
      2 * (encOption (encFinEnum (Fin (n + 1))) e.owner).length +
      2 * (encNat e.credit).length + 2 * (encNat e.refund).length + e.ctx.length + 4 := by
  simp [encACTNote_apply]
  omega

private theorem length_encOwner_le {n : ℕ} (owner : Option (Fin (n + 1))) :
    (encOption (encFinEnum (Fin (n + 1))) owner).length ≤ n + 1 := by
  cases owner with
  | none => simp
  | some i =>
    have hi : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
      simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
    simp only [encOption_some, List.length_cons]
    omega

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
        have hp := length_tripleNatBitsNat_decode w.tail.tail.tail
        have ht : w.tail.tail.tail.length ≤ w.length := by
          simp only [List.length_tail]; omega
        change 16 * (encNat (Decoder.nat.decode (undelimit w.tail.tail.tail))).length +
          16 * (undelimit (dropDelimited w.tail.tail.tail)).length +
          8 * (encNat (Decoder.nat.decode
            (dropDelimited (dropDelimited w.tail.tail.tail)))).length ≤ 16 * w.length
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
                have hu : u.length ≤ w.length := by
                  refine (length_dropDelimited_le _).trans ?_
                  simp only [List.length_tail]; omega
                change 16 * (encOption encNat
                  (if u.isEmpty then none else some (Decoder.nat.decode u.tail))).length ≤
                  16 * w.length
                split_ifs with he
                · simp only [encOption_none, List.length_nil, Nat.mul_zero]; exact Nat.zero_le _
                · have hne : u ≠ [] := by intro h; simp [h] at he
                  have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
                  have ho : (encNat (Decoder.nat.decode u.tail)).length ≤ u.tail.length :=
                    length_encNat_ofBits_le u.tail
                  simp only [encOption_some, List.length_cons, List.length_tail] at ho ⊢
                  omega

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
  · cases h1 : w.tail.headD false
    · simp only [Decoder.sum, h0, h1, Bool.false_eq_true, ↓reduceIte, actBackQEquiv,
        Equiv.coe_fn_symm_mk]
      have ho : (encNat (Decoder.nat.decode w.tail.tail)).length ≤ w.tail.tail.length :=
        length_encNat_ofBits_le w.tail.tail
      simp only [List.length_tail] at ho; omega
    · simp only [Decoder.sum, h0, h1, ↓reduceIte, actBackQEquiv, Equiv.coe_fn_symm_mk]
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
        have hset := length_encList_set_le (encACTIssueEntry n) s.issueReqs rid
          { phase := .decided acc c a, client := cl } 0 8 (fun e' he' => by
            rw [he] at he'; cases he'
            simp [encACTIssueEntry_apply, encIssuePhase, issuePhaseEquiv])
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
          have hset := length_encList_set_le (encACTSpendEntry n) s.spendReqs sid
            { phase := .decided r? nid c d, client := cl } 0
            (4 * (encOption encNat r?).length + 4) (fun e' he' => by
              rw [he] at he'; cases he'
              simp [encACTSpendEntry_apply, encSpendPhase, spendPhaseEquiv]; omega)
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
    · dsimp only
      rw [length_encACTState, length_encACTState, length_encList_snoc]
      simp only [encACTIssueEntry_apply, encIssuePhase, issuePhaseEquiv, encProd_apply, encSum_inl,
        encBits_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.coe_fn_mk,
        List.length_append, List.length_cons, length_delimit] at hx ⊢
      omega
    · exact Nat.le_add_right _ _
  · rename_i rid
    cases s.issueReqs[rid]? with
    | none => exact Nat.le_add_right _ _
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ | decided _ _ _ => exact Nat.le_add_right _ _
      | finalized _ => dsimp only; split_ifs <;> exact Nat.le_add_right _ _
  · rename_i nid c d
    split_ifs
    · cases s.noteOf i nid c with
      | none => exact Nat.le_add_right _ _
      | some note =>
        dsimp only
        split_ifs
        · dsimp only
          rw [length_encACTState, length_encACTState, length_encList_snoc]
          simp only [encACTSpendEntry_apply, encSpendPhase, spendPhaseEquiv, encProd_apply,
            encSum_inl, encBits_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
            Equiv.coe_fn_mk, List.length_append, List.length_cons, length_delimit] at hx ⊢
          omega
        · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  · rename_i sid
    cases s.spendReqs[sid]? with
    | none => exact Nat.le_add_right _ _
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ _ | decided _ _ _ _ => exact Nat.le_add_right _ _
      | finalized _ => dsimp only; split_ifs <;> exact Nat.le_add_right _ _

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
  have hle : 16 * req.length + 4 * n + 128 ≤ 24 * req.length + 4 * n + 128 := by omega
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
      dsimp only
      split_ifs
      · rw [length_encACTState, length_encACTState]
        have hset := length_encList_set_le (encACTIssueEntry n) s.issueReqs rid
          { phase := .finalized (some (2 * rid)), client := cl }
          (4 * c.length + 2 * (encNat a).length) (2 * (encNat (2 * rid)).length)
          (fun e' he' => by
            rw [he] at he'; cases he'
            simp [encACTIssueEntry_apply, encIssuePhase, issuePhaseEquiv]; omega)
        simp only [hlt, ↓reduceIte] at hset
        have hg := length_encNat_add_le s.totalGranted a
        have h2r := length_encNat_double_le rid
        have hown := length_encOwner_le (actOwnerOf s.corrupt cl)
        let newNote : ACTNote n :=
          { id := 2 * rid, owner := actOwnerOf s.corrupt cl, credit := a, refund := 0, ctx := c }
        have hnote : (encList (encACTNote n) (newNote :: s.notes)).length =
            2 * (encACTNote n newNote).length + 1 + (encList (encACTNote n) s.notes).length := by
          rw [encList_cons, List.length_append, length_delimit]
        have hnlen := length_encACTNote newNote
        have h0 : (encNat 0).length = 0 := rfl
        dsimp only [newNote] at hnote hnlen ⊢
        omega
      · rw [length_encACTState, length_encACTState]
        have hset := length_encList_set_le (encACTIssueEntry n) s.issueReqs rid
          { phase := .finalized none, client := cl } 0 0
          (fun e' he' => by
            rw [he] at he'; cases he'
            simp [encACTIssueEntry_apply, encIssuePhase, issuePhaseEquiv]; omega)
        dsimp only at hset ⊢; omega

private theorem length_set_spend_finalized_none {n : ℕ} {s : ACTState n} {sid nid d : ℕ}
    {r? : Option ℕ} {c : List Bool} {cl : Fin (n + 1)}
    (he : s.spendReqs[sid]? = some { phase := .decided r? nid c d, client := cl }) :
    (encACTState n { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, cl⟩ }).length ≤
      (encACTState n s).length := by
  rw [length_encACTState, length_encACTState]
  have hset := length_encList_set_le (encACTSpendEntry n) s.spendReqs sid
    { phase := .finalized none, client := cl } 0 0 (fun e' he' => by
      rw [he] at he'; cases he'
      simp [encACTSpendEntry_apply, encSpendPhase, spendPhaseEquiv])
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
      dsimp only [ACTState.settleSpend]
      cases r? with
      | none => exact (length_set_spend_finalized_none he).trans (Nat.le_add_right _ _)
      | some r =>
        cases hf : findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) c with
        | none => exact (length_set_spend_finalized_none he).trans (Nat.le_add_right _ _)
        | some p =>
          rcases p with ⟨old, idx⟩
          dsimp only [ACTState.settleSpendOnNote]
          split_ifs
          · rw [length_encACTState, length_encACTState]
            obtain ⟨hget, -, hown, hctx⟩ := findACTNoteIdx_eq_some_spec hf
            have hset := length_encList_set_le (encACTSpendEntry n) s.spendReqs sid
              { phase := .finalized (some ⟨2 * sid + 1, r⟩), client := cl }
              (2 * (encNat r).length + 4 * (encNat nid).length +
                4 * c.length + 2 * (encNat d).length)
              (4 * (encNat (2 * sid + 1)).length)
              (fun e' he' => by
                rw [he] at he'; cases he'
                simp [encACTSpendEntry_apply, encSpendPhase, spendPhaseEquiv,
                  encACTSpendResult_apply]; omega)
            simp only [hlt, ↓reduceIte] at hset
            have hnotes := length_encList_set_le (encACTNote n) s.notes idx
              { id := 2 * sid + 1, owner := actOwnerOf s.corrupt cl,
                credit := old.balance - d, refund := r, ctx := c } 0
              (2 * (encNat (2 * sid + 1)).length + 2 * (encNat r).length + 2)
              (fun e' he' => by
                rw [hget] at he'; cases he'
                have hcr := length_encNat_add_sub_le old.credit old.refund d
                simp only [length_encACTNote, ACTNote.balance, hown, hctx] at hcr ⊢
                omega)
            have hg := length_encNat_add_le s.totalGranted r
            have hsp := length_encNat_add_le s.totalSpent d
            have h2s := length_encNat_double_succ_le sid
            dsimp only at hset hnotes ⊢; omega
          · exact (length_set_spend_finalized_none he).trans (Nat.le_add_right _ _)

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
    rw [hdec] at hq
    dsimp only at hq
    exact (fact_preserve_deliverIssue n maxCredit rid s).trans (by omega)
  | deliverSpend sid =>
    rw [hdec] at hq
    dsimp only at hq
    exact (fact_preserve_deliverSpend n maxCredit sid s).trans (by omega)

/-! ### Strict-PPT certificate (`fact_isPPT`) -/

private theorem computable_actGet?_bin {γ α : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {list : γ → List α} {idx : γ → ℕ}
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

private theorem computable_actSet_bin {γ α : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {list : γ → List α} {idx : γ → ℕ} {val : γ → α}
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

private theorem computable_filterMap {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encProd encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).filterMap (f x)) encIn (encList encB) := by
  have htoList : ComputableInPolyTime
      (fun p : γ × α => (f p.1 p.2).elim ([] : List β) fun b => [b])
      (encProd encIn encA) (encList encB) :=
    ComputableInPolyTime.optionElimWithInput (body := fun (_ : γ × α) (b : β) => [b]) hf
      (ComputableInPolyTime.const [])
      (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const []))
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
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encProd encIn encA) (encOption encB)) :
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

private theorem computable_actOwnerOf (n : ℕ) :
    ComputableInPolyTime (fun p : Finset (Fin (n + 1)) × Fin (n + 1) => actOwnerOf p.1 p.2)
      (encProd (encCorrupt n) (encFinEnum (Fin (n + 1))))
      (encOption (encFinEnum (Fin (n + 1)))) :=
  ComputableInPolyTime.of_finite _

private theorem computable_actNote_canSpend (n : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ACTNote n => p.2.canSpend p.1.1 p.1.2)
      (encProd (encProd encNat encNat) (encACTNote n)) encBool := by
  let encP := encProd (encProd encNat encNat) (encACTNote n)
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ACTNote n => p.1.1) encP encNat := by fun_prop
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × ACTNote n => p.1.2) encP encNat := by fun_prop
  have hC : ComputableInPolyTime (fun p : (ℕ × ℕ) × ACTNote n => p.2.credit) encP encNat := by
    fun_prop
  have hR : ComputableInPolyTime (fun p : (ℕ × ℕ) × ACTNote n => p.2.refund) encP encNat := by
    fun_prop
  have hBal := ComputableInPolyTime.binary_add' hC hR
  have hNew := ComputableInPolyTime.binary_sub' hBal hD
  have h1 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.binary_lt' hD hB).prod (ComputableInPolyTime.binary_lt' hC hB))
  have h2 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.binary_lt' hR hB).prod (ComputableInPolyTime.binary_le' hD hBal))
  have h3 := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod
      (ComputableInPolyTime.binary_lt' hNew hB))
  exact h3.of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.mpr (by
    simp only [Function.comp_apply, ACTNote.canSpend, ACTNote.balance, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]
    exact decide_eq_true_iff))

private theorem computable_findACTNoteIdx (n : ℕ) :
    ComputableInPolyTime
      (fun p : List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool =>
        findACTNoteIdx p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encList (encACTNote n))
        (encProd encNat (encProd (encOption (encFinEnum (Fin (n + 1)))) encBits)))
      (encOption (encProd (encACTNote n) encUnary)) := by
  let encP := encProd (encList (encACTNote n))
    (encProd encNat (encProd (encOption (encFinEnum (Fin (n + 1)))) encBits))
  let encQ := encProd encP (encProd (encACTNote n) encUnary)
  have hidEq : ComputableInPolyTime
      (fun q : (List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool) × (ACTNote n × ℕ) =>
        q.2.1.id == q.1.2.1) encQ encBool :=
    (ComputableInPolyTime.decide_eq'
      (by fun_prop : ComputableInPolyTime
        (fun q : (List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool) × (ACTNote n × ℕ) =>
          q.2.1.id) encQ encNat)
      (by fun_prop : ComputableInPolyTime
        (fun q : (List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool) × (ACTNote n × ℕ) =>
          q.1.2.1) encQ encNat)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hoEq : ComputableInPolyTime
      (fun p : Option (Fin (n + 1)) × Option (Fin (n + 1)) => p.1 == p.2)
      (encProd (encOption (encFinEnum (Fin (n + 1)))) (encOption (encFinEnum (Fin (n + 1)))))
      encBool := ComputableInPolyTime.of_finite _
  have hoPair : ComputableInPolyTime
      (fun q : (List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool) × (ACTNote n × ℕ) =>
        (q.2.1.owner, q.1.2.2.1)) encQ
      (encProd (encOption (encFinEnum (Fin (n + 1)))) (encOption (encFinEnum (Fin (n + 1))))) := by
    fun_prop
  have hcEq : ComputableInPolyTime
      (fun q : (List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool) × (ACTNote n × ℕ) =>
        q.2.1.ctx == q.1.2.2.2) encQ encBool :=
    (ComputableInPolyTime.decide_eq'
      (by fun_prop : ComputableInPolyTime
        (fun q : (List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool) × (ACTNote n × ℕ) =>
          q.2.1.ctx) encQ encBits)
      (by fun_prop : ComputableInPolyTime
        (fun q : (List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool) × (ACTNote n × ℕ) =>
          q.1.2.2.2) encQ encBits)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hzip : ComputableInPolyTime
      (fun p : List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool => p.1.zipIdx)
      encP (encList (encProd (encACTNote n) encUnary)) := by fun_prop
  exact (ComputableInPolyTime.findWithInput
    (test := fun (p : List (ACTNote n) × ℕ × Option (Fin (n + 1)) × List Bool)
      (q : ACTNote n × ℕ) => q.1.id == p.2.1 && q.1.owner == p.2.2.1 && q.1.ctx == p.2.2.2)
    hzip (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hidEq.prod (hoEq.comp hoPair))).prod hcEq)))

private theorem computable_actOpenIssueViews (n : ℕ) :
    ComputableInPolyTime (ACTState.openIssueViews (n := n))
      (encACTState n) (encList (encACTIssueView n)) := by
  let encP := encProd (encACTState n) (encProd (encACTIssueEntry n) encUnary)
  let encCtx := encProd (encFinEnum (Fin (n + 1))) encNat
  have hiz : ComputableInPolyTime (fun s : ACTState n => s.issueReqs.zipIdx)
      (encACTState n) (encList (encProd (encACTIssueEntry n) encUnary)) := by fun_prop
  have hun : ComputableInPolyTime
      (fun p : ACTState n × (ACTIssueEntry n × ℕ) =>
        ((p.2.1.client, p.2.2), issuePhaseEquiv p.2.1.phase))
      encP (encProd encCtx encIssuePhaseSum) :=
    ((by fun_prop : ComputableInPolyTime
      (fun p : ACTState n × (ACTIssueEntry n × ℕ) => p.2.1.client) encP _).prod
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))).prod
      ((by fun_prop : ComputableInPolyTime
        (fun p : ACTState n × (ACTIssueEntry n × ℕ) => p.2.1.phase) encP encIssuePhase).of_enc_eq
        fun _ => rfl)
  have h1 : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ℕ) × (List Bool × ℕ) =>
        some ({ reqId := q.1.2, client := q.1.1, ctx := q.2.1, amt := q.2.2, decision := none } :
          ACTIssueView n))
      (encProd encCtx (encProd encBits encNat)) (encOption (encACTIssueView n)) :=
    (ComputableInPolyTime.optionSome _).comp (encACTIssueView_mk_polyTime n
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (ComputableInPolyTime.const none))
  have h2 : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ℕ) × (Bool × List Bool × ℕ) =>
        some ({ reqId := q.1.2, client := q.1.1, ctx := q.2.2.1, amt := q.2.2.2,
                decision := some q.2.1 } : ACTIssueView n))
      (encProd encCtx (encProd encBool (encProd encBits encNat))) (encOption (encACTIssueView n)) :=
    (ComputableInPolyTime.optionSome _).comp (encACTIssueView_mk_polyTime n
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      ((ComputableInPolyTime.optionSome encBool).comp (by fun_prop)))
  have h3 : ComputableInPolyTime
      (fun _ : (Fin (n + 1) × ℕ) × Option ℕ => (none : Option (ACTIssueView n)))
      (encProd encCtx (encOption encNat)) (encOption (encACTIssueView n)) :=
    ComputableInPolyTime.const none
  have hbody : ComputableInPolyTime
      (fun p : ACTState n × (ACTIssueEntry n × ℕ) =>
        match p.2.1.phase with
        | .pending ctx amt =>
          some { reqId := p.2.2, client := p.2.1.client, ctx, amt, decision := none }
        | .decided acc ctx amt =>
          some { reqId := p.2.2, client := p.2.1.client, ctx, amt, decision := some acc }
        | .finalized _ => none)
      encP (encOption (encACTIssueView n)) :=
    ((computable_sum3 h1 h2 h3).comp hun).of_enc_eq fun ⟨_, ⟨⟨ph, _⟩, _⟩⟩ => by cases ph <;> rfl
  exact computable_filterMap hiz hbody

private theorem computable_actOpenSpendViews (n : ℕ) :
    ComputableInPolyTime (ACTState.openSpendViews (n := n))
      (encACTState n) (encList encACTSpendView) := by
  let encP := encProd (encACTState n) (encProd (encACTSpendEntry n) encUnary)
  have hsz : ComputableInPolyTime (fun s : ACTState n => s.spendReqs.zipIdx)
      (encACTState n) (encList (encProd (encACTSpendEntry n) encUnary)) := by fun_prop
  have hun : ComputableInPolyTime
      (fun p : ACTState n × (ACTSpendEntry n × ℕ) => (p.2.2, spendPhaseEquiv p.2.1.phase))
      encP (encProd encNat encSpendPhaseSum) :=
    (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun p : ACTState n × (ACTSpendEntry n × ℕ) => p.2.1.phase) encP encSpendPhase).of_enc_eq
        fun _ => rfl)
  have h1 : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List Bool × ℕ) =>
        some ({ sid := q.1, ctx := q.2.2.1, debit := q.2.2.2, decision := none } : ACTSpendView))
      (encProd encNat (encProd encNat (encProd encBits encNat))) (encOption encACTSpendView) :=
    (ComputableInPolyTime.optionSome _).comp (encACTSpendView_mk_polyTime
      (by fun_prop) (by fun_prop) (by fun_prop) (ComputableInPolyTime.const none))
  have h2 : ComputableInPolyTime
      (fun q : ℕ × (Option ℕ × ℕ × List Bool × ℕ) =>
        some ({ sid := q.1, ctx := q.2.2.2.1, debit := q.2.2.2.2,
                decision := some q.2.1 } : ACTSpendView))
      (encProd encNat (encProd (encOption encNat) (encProd encNat (encProd encBits encNat))))
      (encOption encACTSpendView) :=
    (ComputableInPolyTime.optionSome _).comp (encACTSpendView_mk_polyTime
      (by fun_prop) (by fun_prop) (by fun_prop)
      ((ComputableInPolyTime.optionSome (encOption encNat)).comp (by fun_prop)))
  have h3 : ComputableInPolyTime
      (fun _ : ℕ × Option ACTSpendResult => (none : Option ACTSpendView))
      (encProd encNat (encOption encACTSpendResult)) (encOption encACTSpendView) :=
    ComputableInPolyTime.const none
  have hbody : ComputableInPolyTime
      (fun p : ACTState n × (ACTSpendEntry n × ℕ) =>
        match p.2.1.phase with
        | .pending _ ctx debit => some { sid := p.2.2, ctx, debit, decision := none }
        | .decided r? _ ctx debit => some { sid := p.2.2, ctx, debit, decision := some r? }
        | .finalized _ => none)
      encP (encOption encACTSpendView) :=
    ((computable_sum3 h1 h2 h3).comp hun).of_enc_eq fun ⟨_, ⟨⟨ph, _⟩, _⟩⟩ => by cases ph <;> rfl
  exact computable_filterMap hsz hbody

private theorem computable_actNextPendingIssue (n : ℕ) :
    ComputableInPolyTime (ACTState.nextPendingIssue (n := n))
      (encACTState n) (actPartyPort n).reply := by
  let encP := encProd (encACTState n) (encProd (encACTIssueEntry n) encUnary)
  let encCtx := encProd (encFinEnum (Fin (n + 1))) encNat
  have hiz : ComputableInPolyTime (fun s : ACTState n => s.issueReqs.zipIdx)
      (encACTState n) (encList (encProd (encACTIssueEntry n) encUnary)) := by fun_prop
  have hun : ComputableInPolyTime
      (fun p : ACTState n × (ACTIssueEntry n × ℕ) =>
        ((p.2.1.client, p.2.2), issuePhaseEquiv p.2.1.phase))
      encP (encProd encCtx encIssuePhaseSum) :=
    ((by fun_prop : ComputableInPolyTime
      (fun p : ACTState n × (ACTIssueEntry n × ℕ) => p.2.1.client) encP _).prod
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))).prod
      ((by fun_prop : ComputableInPolyTime
        (fun p : ACTState n × (ACTIssueEntry n × ℕ) => p.2.1.phase) encP encIssuePhase).of_enc_eq
        fun _ => rfl)
  have h1 : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ℕ) × (List Bool × ℕ) =>
        some (ACTOutput.pendingIssue q.1.2 q.1.1 q.2.1 q.2.2))
      (encProd encCtx (encProd encBits encNat)) (actPartyPort n).reply := by
    have h : ComputableInPolyTime
        (fun q : (Fin (n + 1) × ℕ) × (List Bool × ℕ) =>
          (some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q.1.2, q.1.1, q.2.1, q.2.2)))))) :
            Option (ACTOutSum n)))
        (encProd encCtx (encProd encBits encNat)) (encOption (encACTOutSum n)) :=
      (ComputableInPolyTime.optionSome (encACTOutSum n)).comp
        ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
          ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
            ((ComputableInPolyTime.sumInl _ _).comp
              ((by fun_prop : ComputableInPolyTime
                (fun q : (Fin (n + 1) × ℕ) × (List Bool × ℕ) => q.1.2)
                (encProd encCtx (encProd encBits encNat)) encNat).prod
                ((by fun_prop : ComputableInPolyTime
                  (fun q : (Fin (n + 1) × ℕ) × (List Bool × ℕ) => q.1.1)
                  (encProd encCtx (encProd encBits encNat)) (encFinEnum (Fin (n + 1)))).prod
                  (ComputableInPolyTime.snd _ _))))))))
    exact h.of_enc_eq fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : ACTState n × (ACTIssueEntry n × ℕ) =>
        match p.2.1.phase with
        | .pending ctx amt => some (ACTOutput.pendingIssue p.2.2 p.2.1.client ctx amt)
        | _ => none)
      encP (actPartyPort n).reply :=
    ((computable_sum3 h1 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none)).comp hun).of_enc_eq fun ⟨_, ⟨⟨ph, _⟩, _⟩⟩ => by
        cases ph <;> rfl
  exact computable_findSome? hiz hbody

private theorem computable_actNextPendingSpend (n : ℕ) :
    ComputableInPolyTime (ACTState.nextPendingSpend (n := n))
      (encACTState n) (actPartyPort n).reply := by
  let encP := encProd (encACTState n) (encProd (encACTSpendEntry n) encUnary)
  have hsz : ComputableInPolyTime (fun s : ACTState n => s.spendReqs.zipIdx)
      (encACTState n) (encList (encProd (encACTSpendEntry n) encUnary)) := by fun_prop
  have hun : ComputableInPolyTime
      (fun p : ACTState n × (ACTSpendEntry n × ℕ) => (p.2.2, spendPhaseEquiv p.2.1.phase))
      encP (encProd encNat encSpendPhaseSum) :=
    (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun p : ACTState n × (ACTSpendEntry n × ℕ) => p.2.1.phase) encP encSpendPhase).of_enc_eq
        fun _ => rfl)
  have h1 : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List Bool × ℕ) =>
        some (ACTOutput.pendingSpend (n := n) q.1 q.2.2.1 q.2.2.2))
      (encProd encNat (encProd encNat (encProd encBits encNat))) (actPartyPort n).reply := by
    have h : ComputableInPolyTime
        (fun q : ℕ × (ℕ × List Bool × ℕ) =>
          (some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (q.1, q.2.2.1, q.2.2.2)))))) :
            Option (ACTOutSum n)))
        (encProd encNat (encProd encNat (encProd encBits encNat))) (encOption (encACTOutSum n)) :=
      (ComputableInPolyTime.optionSome (encACTOutSum n)).comp
        ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
          ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
            ((ComputableInPolyTime.sumInr _ _).comp
              ((ComputableInPolyTime.fst _ _).prod (by fun_prop : ComputableInPolyTime
                (fun q : ℕ × (ℕ × List Bool × ℕ) => q.2.2)
                (encProd encNat (encProd encNat (encProd encBits encNat)))
                (encProd encBits encNat))))))))
    exact h.of_enc_eq fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : ACTState n × (ACTSpendEntry n × ℕ) =>
        match p.2.1.phase with
        | .pending _ ctx debit => some (ACTOutput.pendingSpend (n := n) p.2.2 ctx debit)
        | _ => none)
      encP (actPartyPort n).reply :=
    ((computable_sum3 h1 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none)).comp hun).of_enc_eq fun ⟨_, ⟨⟨ph, _⟩, _⟩⟩ => by
        cases ph <;> rfl
  exact computable_findSome? hsz hbody

private theorem computable_act_issueDecide_some (n : ℕ) :
    ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × ACTIssueEntry n =>
        match r.2.phase with
        | .pending c a =>
          let e' : ACTIssueEntry n := ⟨.decided r.1.2.2 c a, r.2.client⟩
          { r.1.1.2 with issueReqs := r.1.1.2.issueReqs.set r.1.2.1 e' }
        | _ => r.1.1.2)
      (encProd (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat encBool)) (encACTIssueEntry n))
      (encACTState n) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encNat encBool)
  let encBase := encProd encQ (encFinEnum (Fin (n + 1)))
  have hun : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × ACTIssueEntry n =>
        ((r.1, r.2.client), issuePhaseEquiv r.2.phase))
      (encProd encQ (encACTIssueEntry n)) (encProd encBase encIssuePhaseSum) :=
    ((ComputableInPolyTime.fst _ _).prod (by fun_prop)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : ((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × ACTIssueEntry n => r.2.phase)
        _ encIssuePhase).of_enc_eq fun _ => rfl)
  have hdecPh : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × Fin (n + 1)) × (List Bool × ℕ) =>
        ACTIssuePhase.decided p.1.1.2.2 p.2.1 p.2.2)
      (encProd encBase (encProd encBits encNat)) encIssuePhase :=
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × Fin (n + 1)) × (List Bool × ℕ) =>
          p.1.1.2.2) _ encBool).prod (ComputableInPolyTime.snd _ _))) : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × Fin (n + 1)) × (List Bool × ℕ) =>
        (Sum.inr (Sum.inl (p.1.1.2.2, p.2.1, p.2.2)) : ACTIssuePhaseSum))
      _ encIssuePhaseSum).of_enc_eq fun _ => rfl
  have h1 : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × Fin (n + 1)) × (List Bool × ℕ) =>
        let e' : ACTIssueEntry n := ⟨.decided p.1.1.2.2 p.2.1 p.2.2, p.1.2⟩
        ({ p.1.1.1.2 with issueReqs := p.1.1.1.2.issueReqs.set p.1.1.2.1 e' } : ACTState n))
      (encProd encBase (encProd encBits encNat)) (encACTState n) :=
    encACTState_mk_polyTime n (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (computable_actSet_bin (encACTIssueEntry n) (by fun_prop) (by fun_prop)
        (encACTIssueEntry_mk_polyTime n hdecPh (by fun_prop))) (by fun_prop) (by fun_prop)
  have hkeep2 : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × Fin (n + 1)) ×
          (Bool × List Bool × ℕ) => p.1.1.1.2)
      (encProd encBase (encProd encBool (encProd encBits encNat))) (encACTState n) := by fun_prop
  have hkeep3 : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Bool)) × Fin (n + 1)) × Option ℕ => p.1.1.1.2)
      (encProd encBase (encOption encNat)) (encACTState n) := by fun_prop
  exact ((computable_sum3 h1 hkeep2 hkeep3).comp hun).of_enc_eq fun ⟨_, ⟨ph, _⟩⟩ => by
    cases ph <;> rfl

private theorem computable_act_issueDecide (n : ℕ) {maxCredit ctxBound : ℕ → ℕ} :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Bool) =>
        factOnInput maxCredit ctxBound 0 (.issueDecide q.2.1 q.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encNat encBool))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encNat encBool)
  have hget : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Bool) => q.1.2.issueReqs[q.2.1]?)
      encQ (encOption (encACTIssueEntry n)) :=
    computable_actGet?_bin (encACTIssueEntry n) (by fun_prop) (by fun_prop)
  have hstQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Bool) => q.1.2) encQ (encACTState n) := by fun_prop
  have hst := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × (ℕ × Bool)) (e : ACTIssueEntry n) =>
      match e.phase with
      | .pending c a =>
        { q.1.2 with issueReqs := q.1.2.issueReqs.set q.2.1 ⟨.decided q.2.2 c a, e.client⟩ }
      | _ => q.1.2) hget hstQ (computable_act_issueDecide_some n)
  refine ((ComputableInPolyTime.const (encOut := (actPartyPort n).reply)
    (none : Option (ACTOutput n))).prod hst).of_enc_eq fun q => ?_
  dsimp only [factOnInput]; simp only [↓reduceIte]
  cases q.1.2.issueReqs[q.2.1]? with
  | none => rfl
  | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl

private theorem computable_act_spendRefund_some (n : ℕ) :
    ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × ACTSpendEntry n =>
        match r.2.phase with
        | .pending nid ctx d =>
          let e' : ACTSpendEntry n := ⟨.decided r.1.2.2 nid ctx d, r.2.client⟩
          { r.1.1.2 with spendReqs := r.1.1.2.spendReqs.set r.1.2.1 e' }
        | _ => r.1.1.2)
      (encProd (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat (encOption encNat))) (encACTSpendEntry n))
      (encACTState n) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (encProd encNat (encOption encNat))
  let encBase := encProd encQ (encFinEnum (Fin (n + 1)))
  have hun : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × ACTSpendEntry n =>
        ((r.1, r.2.client), spendPhaseEquiv r.2.phase))
      (encProd encQ (encACTSpendEntry n)) (encProd encBase encSpendPhaseSum) :=
    ((ComputableInPolyTime.fst _ _).prod (by fun_prop)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : ((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × ACTSpendEntry n => r.2.phase)
        _ encSpendPhase).of_enc_eq fun _ => rfl)
  have hdecPh : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × Fin (n + 1)) ×
          (ℕ × List Bool × ℕ) =>
        ACTSpendPhase.decided p.1.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encBase (encProd encNat (encProd encBits encNat))) encSpendPhase :=
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × Fin (n + 1)) ×
            (ℕ × List Bool × ℕ) => p.1.1.2.2) _ (encOption encNat)).prod
        (ComputableInPolyTime.snd _ _))) : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × Fin (n + 1)) ×
          (ℕ × List Bool × ℕ) =>
        (Sum.inr (Sum.inl (p.1.1.2.2, p.2.1, p.2.2.1, p.2.2.2)) : ACTSpendPhaseSum))
      _ encSpendPhaseSum).of_enc_eq fun _ => rfl
  have h1 : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × Fin (n + 1)) ×
          (ℕ × List Bool × ℕ) =>
        let e' : ACTSpendEntry n := ⟨.decided p.1.1.2.2 p.2.1 p.2.2.1 p.2.2.2, p.1.2⟩
        ({ p.1.1.1.2 with spendReqs := p.1.1.1.2.spendReqs.set p.1.1.2.1 e' } : ACTState n))
      (encProd encBase (encProd encNat (encProd encBits encNat))) (encACTState n) :=
    encACTState_mk_polyTime n (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (computable_actSet_bin (encACTSpendEntry n) (by fun_prop) (by fun_prop)
        (encACTSpendEntry_mk_polyTime n hdecPh (by fun_prop))) (by fun_prop)
  have hkeep2 : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × Fin (n + 1)) ×
          (Option ℕ × ℕ × List Bool × ℕ) => p.1.1.1.2)
      (encProd encBase (encProd (encOption encNat) (encProd encNat (encProd encBits encNat))))
      (encACTState n) := by fun_prop
  have hkeep3 : ComputableInPolyTime
      (fun p : (((Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) × Fin (n + 1)) ×
          Option ACTSpendResult => p.1.1.1.2)
      (encProd encBase (encOption encACTSpendResult)) (encACTState n) := by fun_prop
  exact ((computable_sum3 h1 hkeep2 hkeep3).comp hun).of_enc_eq fun ⟨_, ⟨ph, _⟩⟩ => by
    cases ph <;> rfl

private theorem computable_act_spendRefund_upd (n : ℕ) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) =>
        match q.1.2.spendReqs[q.2.1]? with
        | some { phase := .pending nid ctx d, client } =>
          let e' : ACTSpendEntry n := ⟨.decided q.2.2 nid ctx d, client⟩
          { q.1.2 with spendReqs := q.1.2.spendReqs.set q.2.1 e' }
        | _ => q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat (encOption encNat)))
      (encACTState n) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (encProd encNat (encOption encNat))
  have hget : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) => q.1.2.spendReqs[q.2.1]?)
      encQ (encOption (encACTSpendEntry n)) :=
    computable_actGet?_bin (encACTSpendEntry n) (by fun_prop) (by fun_prop)
  have hstQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) => q.1.2) encQ (encACTState n) := by
    fun_prop
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) (e : ACTSpendEntry n) =>
      match e.phase with
      | .pending nid ctx d =>
        let e' : ACTSpendEntry n := ⟨.decided q.2.2 nid ctx d, e.client⟩
        { q.1.2 with spendReqs := q.1.2.spendReqs.set q.2.1 e' }
      | _ => q.1.2) hget hstQ (computable_act_spendRefund_some n)).of_enc_eq fun q => ?_
  cases q.1.2.spendReqs[q.2.1]? with
  | none => rfl
  | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl

private theorem computable_act_spendRefund (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) =>
        factOnInput maxCredit ctxBound 0 (.spendRefund q.2.1 q.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat (encOption encNat)))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (encProd encNat (encOption encNat))
  have hsecQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) => q.1.2.secParam) encQ encUnary := by
    fun_prop
  have hok := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ)) (r : ℕ) =>
      decide (r < maxCredit q.1.2.secParam))
    (by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) => q.2.2) encQ (encOption encNat))
    (ComputableInPolyTime.const true)
    (ComputableInPolyTime.binary_lt' (by fun_prop) (hmax.comp (hsecQ.comp (by fun_prop))))
  have hokD : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) =>
        decide ((q.2.2.elim true fun r => decide (r < maxCredit q.1.2.secParam)) = true))
      encQ encBool := hok.of_enc_eq fun _ => by simp
  have hstQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × Option ℕ) => q.1.2) encQ (encACTState n) := by
    fun_prop
  refine ((ComputableInPolyTime.const (encOut := (actPartyPort n).reply)
    (none : Option (ACTOutput n))).prod
    (ComputableInPolyTime.ite_decide hokD (computable_act_spendRefund_upd n)
      hstQ)).of_enc_eq fun q => ?_
  dsimp only [factOnInput]; simp only [↓reduceIte]
  cases hr : q.2.2 with
  | none =>
    cases q.1.2.spendReqs[q.2.1]? with
    | none => rfl
    | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl
  | some r =>
    by_cases hc : r < maxCredit q.1.2.secParam
    · simp only [hc, decide_true, ↓reduceIte, Option.elim_some]
      cases q.1.2.spendReqs[q.2.1]? with
      | none => rfl
      | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl
    · simp [hc]

private theorem computable_act_noop (n : ℕ) {α : Type} (eα : α ↪ List Bool) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × α => ((none : Option (ACTOutput n)), q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) eα)
      (encProd (actPartyPort n).reply (encACTState n)) :=
  (ComputableInPolyTime.const none).prod (by fun_prop)

private theorem computable_act_ctxLe {γ : Type} {encIn : γ ↪ List Bool}
    {ctxBound : ℕ → ℕ} (hctx : ComputableInPolyTime ctxBound encUnary encUnary)
    {sec : γ → ℕ} {ctx : γ → List Bool}
    (hsec : ComputableInPolyTime sec encIn encUnary)
    (hc : ComputableInPolyTime ctx encIn encBits) :
    ComputableInPolyTime (fun x => decide ((ctx x).length ≤ ctxBound (sec x))) encIn encBool :=
  ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hc) (hctx.comp hsec)

private theorem computable_act_issueReq (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        if decide (q.2.1.length ≤ ctxBound q.1.2.secParam) &&
            decide (1 ≤ q.2.2 ∧ q.2.2 < maxCredit q.1.2.secParam) then
          (some (ACTOutput.issueId q.1.2.issueReqs.length),
            { q.1.2 with issueReqs := q.1.2.issueReqs ++
              [{ phase := .pending q.2.1 q.2.2, client := q.1.1 }] })
        else (none, q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encBits encNat))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) (encProd encBits encNat)
  have hsec : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) => q.1.2.secParam) encQ encUnary := by
    fun_prop
  have hamt : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) => q.2.2) encQ encNat := by fun_prop
  have hctxQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) => q.2.1) encQ encBits := by fun_prop
  have hpos := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hamt
  have hlt := ComputableInPolyTime.binary_lt' hamt (hmax.comp hsec)
  have hcAll : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        decide ((decide (q.2.1.length ≤ ctxBound q.1.2.secParam) &&
          decide (1 ≤ q.2.2 ∧ q.2.2 < maxCredit q.1.2.secParam)) = true)) encQ encBool :=
    (ComputableInPolyTime.bool_and.comp
      ((computable_act_ctxLe hctx hsec hctxQ).prod
        (ComputableInPolyTime.bool_and.comp (hpos.prod hlt)))).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [decide_eq_true_eq]))
  have hId : ComputableInPolyTime (fun r : ℕ => ACTOutput.issueId (n := n) r)
      encNat (actInputPort n).reply :=
    (ComputableInPolyTime.sumInl encNat _ : ComputableInPolyTime
      (fun r : ℕ => (Sum.inl r : ACTOutSum n)) encNat (encACTOutSum n)).of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        some (ACTOutput.issueId (n := n) q.1.2.issueReqs.length))
      encQ (actPartyPort n).reply :=
    (ComputableInPolyTime.optionSome _).comp (hId.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  have hph : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) => ACTIssuePhase.pending q.2.1 q.2.2)
      encQ encIssuePhase :=
    ((ComputableInPolyTime.sumInl _ _).comp (ComputableInPolyTime.snd _ _) : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        (Sum.inl q.2 : ACTIssuePhaseSum)) encQ encIssuePhaseSum).of_enc_eq fun _ => rfl
  have happ := ComputableInPolyTime.listAppend'
    (by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) => q.1.2.issueReqs) encQ _)
    (ComputableInPolyTime.cons' (encACTIssueEntry_mk_polyTime n hph
      (by fun_prop : ComputableInPolyTime
        (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) => q.1.1) encQ _))
      (ComputableInPolyTime.const []))
  have hst : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (List Bool × ℕ) =>
        ({ q.1.2 with issueReqs := q.1.2.issueReqs ++
          [{ phase := .pending q.2.1 q.2.2, client := q.1.1 }] } : ACTState n))
      encQ (encACTState n) :=
    encACTState_mk_polyTime n hsec (by fun_prop) (by fun_prop) (by fun_prop)
      happ (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.ite_decide hcAll (hout.prod hst)
    (computable_act_noop n (encProd encBits encNat))

private theorem computable_act_spendReq_cond (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        decide (q.2.2.1.length ≤ ctxBound q.1.2.secParam &&
          match q.1.2.noteOf q.1.1 q.2.1 q.2.2.1 with
          | some note => note.canSpend (maxCredit q.1.2.secParam) q.2.2.2
          | none => false))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat (encProd encBits encNat))) encBool := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (encProd encNat (encProd encBits encNat))
  have hsec : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) => q.1.2.secParam) encQ encUnary :=
    by fun_prop
  have hown := (computable_actOwnerOf n).comp (by fun_prop : ComputableInPolyTime
    (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) => (q.1.2.corrupt, q.1.1)) encQ _)
  have hctxQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) => q.2.2.1) encQ encBits := by
    fun_prop
  have hfind := (computable_findACTNoteIdx n).comp
    ((by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) => q.1.2.notes) encQ _).prod
      ((by fun_prop : ComputableInPolyTime
        (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) => q.2.1) encQ encNat).prod
        (hown.prod hctxQ)))
  have hnote : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        q.1.2.noteOf q.1.1 q.2.1 q.2.2.1) encQ (encOption (encACTNote n)) :=
    (hfind.optionMapWithInput (f := fun _ (p : ACTNote n × ℕ) => p.1) (by fun_prop)).of_enc_eq
      fun _ => rfl
  have hcan := ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ)) (note : ACTNote n) =>
      note.canSpend (maxCredit q.1.2.secParam) q.2.2.2)
    hnote (ComputableInPolyTime.const false)
    ((computable_actNote_canSpend n).comp
      (((hmax.comp (hsec.comp (ComputableInPolyTime.fst _ _))).prod
        (by fun_prop : ComputableInPolyTime
          (fun r : ((Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ)) × ACTNote n => r.1.2.2.2)
          _ encNat)).prod (ComputableInPolyTime.snd _ _)))
  exact (ComputableInPolyTime.bool_and.comp
    ((computable_act_ctxLe hctx hsec hctxQ).prod hcan)).of_enc_eq fun q => by
      cases hq : q.1.2.noteOf q.1.1 q.2.1 q.2.2.1 <;> simp [hq]

private theorem computable_act_spendReq (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        if decide (q.2.2.1.length ≤ ctxBound q.1.2.secParam) then
          match q.1.2.noteOf q.1.1 q.2.1 q.2.2.1 with
          | some note =>
            if note.canSpend (maxCredit q.1.2.secParam) q.2.2.2 then
              (some (ACTOutput.spendId q.1.2.spendReqs.length),
                { q.1.2 with spendReqs := q.1.2.spendReqs ++
                  [{ phase := .pending q.2.1 q.2.2.1 q.2.2.2, client := q.1.1 }] })
            else (none, q.1.2)
          | none => (none, q.1.2)
        else (none, q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
        (encProd encNat (encProd encBits encNat)))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (encProd encNat (encProd encBits encNat))
  have hId : ComputableInPolyTime (fun r : ℕ => ACTOutput.spendId (n := n) r)
      encNat (actInputPort n).reply :=
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      (ComputableInPolyTime.sumInl _ _)) : ComputableInPolyTime
        (fun r : ℕ => (Sum.inr (Sum.inr (Sum.inl r)) : ACTOutSum n))
        encNat (encACTOutSum n)).of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        some (ACTOutput.spendId (n := n) q.1.2.spendReqs.length))
      encQ (actPartyPort n).reply :=
    (ComputableInPolyTime.optionSome _).comp (hId.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  have hph : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        ACTSpendPhase.pending q.2.1 q.2.2.1 q.2.2.2) encQ encSpendPhase :=
    ((ComputableInPolyTime.sumInl _ _).comp (ComputableInPolyTime.snd _ _) : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        (Sum.inl q.2 : ACTSpendPhaseSum)) encQ encSpendPhaseSum).of_enc_eq fun _ => rfl
  have happ := ComputableInPolyTime.listAppend'
    (by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) => q.1.2.spendReqs) encQ _)
    (ComputableInPolyTime.cons' (encACTSpendEntry_mk_polyTime n hph
      (by fun_prop : ComputableInPolyTime
        (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) => q.1.1) encQ _))
      (ComputableInPolyTime.const []))
  have hst : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × (ℕ × List Bool × ℕ) =>
        ({ q.1.2 with spendReqs := q.1.2.spendReqs ++
          [{ phase := .pending q.2.1 q.2.2.1 q.2.2.2, client := q.1.1 }] } : ACTState n))
      encQ (encACTState n) :=
    encACTState_mk_polyTime n (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) happ (by fun_prop)
  refine (ComputableInPolyTime.ite_decide (computable_act_spendReq_cond n hmax hctx)
    (hout.prod hst) (computable_act_noop n _)).of_enc_eq fun q => ?_
  by_cases hc : q.2.2.1.length ≤ ctxBound q.1.2.secParam
  · simp only [hc, decide_true, Bool.true_and, ↓reduceIte]
    cases hq : q.1.2.noteOf q.1.1 q.2.1 q.2.2.1 with
    | none => simp only [Bool.false_eq_true, ↓reduceIte]
    | some note => rfl
  · simp [hc]

private theorem computable_act_pollIssue (n : ℕ) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × ℕ =>
        (match q.1.2.issueReqs[q.2]? with
          | some { phase := .finalized nid?, client } =>
            if client == q.1.1 then some (ACTOutput.issueResult nid?) else none
          | _ => none, q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat
  let encBase := encProd (encFinEnum (Fin (n + 1))) (encFinEnum (Fin (n + 1)))
  have hfeq : ComputableInPolyTime (fun p : Fin (n + 1) × Fin (n + 1) => p.1 == p.2)
      encBase encBool := ComputableInPolyTime.of_finite _
  have hget : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × ℕ => q.1.2.issueReqs[q.2]?)
      encQ (encOption (encACTIssueEntry n)) :=
    computable_actGet?_bin (encACTIssueEntry n) (by fun_prop) (by fun_prop)
  have hun : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTIssueEntry n =>
        ((r.2.client, r.1.1.1), issuePhaseEquiv r.2.phase))
      (encProd encQ (encACTIssueEntry n)) (encProd encBase encIssuePhaseSum) :=
    ((by fun_prop : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTIssueEntry n => (r.2.client, r.1.1.1))
      _ encBase)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTIssueEntry n => r.2.phase)
        _ encIssuePhase).of_enc_eq fun _ => rfl)
  have hres : ComputableInPolyTime
      (fun p : (Fin (n + 1) × Fin (n + 1)) × Option ℕ =>
        some (ACTOutput.issueResult (n := n) p.2))
      (encProd encBase (encOption encNat)) (actPartyPort n).reply :=
    ((ComputableInPolyTime.optionSome _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInl _ _).comp (ComputableInPolyTime.snd _ _))) :
        ComputableInPolyTime
          (fun p : (Fin (n + 1) × Fin (n + 1)) × Option ℕ =>
            (some (Sum.inr (Sum.inl p.2)) : Option (ACTOutSum n)))
          (encProd encBase (encOption encNat)) (encOption (encACTOutSum n))).of_enc_eq fun _ => rfl
  have hcondD : ComputableInPolyTime
      (fun p : (Fin (n + 1) × Fin (n + 1)) × Option ℕ => decide ((p.1.1 == p.1.2) = true))
      (encProd encBase (encOption encNat)) encBool :=
    (hfeq.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have h3 := ComputableInPolyTime.ite_decide hcondD hres (ComputableInPolyTime.const none)
  have hsome : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTIssueEntry n =>
        match r.2.phase with
        | .finalized nid? =>
          if r.2.client == r.1.1.1 then some (ACTOutput.issueResult nid?) else none
        | _ => none)
      (encProd encQ (encACTIssueEntry n)) (actPartyPort n).reply :=
    ((computable_sum3 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none) h3).comp hun).of_enc_eq fun ⟨_, ⟨ph, _⟩⟩ => by
        cases ph <;> rfl
  have hstQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × ℕ => q.1.2) encQ (encACTState n) := by fun_prop
  refine ((ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × ℕ) (e : ACTIssueEntry n) =>
      match e.phase with
      | .finalized nid? => if e.client == q.1.1 then some (ACTOutput.issueResult nid?) else none
      | _ => none) hget
    (ComputableInPolyTime.const (encOut := (actPartyPort n).reply)
      (none : Option (ACTOutput n))) hsome).prod hstQ).of_enc_eq fun q => ?_
  cases q.1.2.issueReqs[q.2]? with
  | none => rfl
  | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl

private theorem computable_act_pollSpend (n : ℕ) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × ℕ =>
        (match q.1.2.spendReqs[q.2]? with
          | some { phase := .finalized res?, client } =>
            if client == q.1.1 then some (ACTOutput.spendResult res?) else none
          | _ => none, q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encNat
  let encBase := encProd (encFinEnum (Fin (n + 1))) (encFinEnum (Fin (n + 1)))
  have hfeq : ComputableInPolyTime (fun p : Fin (n + 1) × Fin (n + 1) => p.1 == p.2)
      encBase encBool := ComputableInPolyTime.of_finite _
  have hget : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × ℕ => q.1.2.spendReqs[q.2]?)
      encQ (encOption (encACTSpendEntry n)) :=
    computable_actGet?_bin (encACTSpendEntry n) (by fun_prop) (by fun_prop)
  have hun : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTSpendEntry n =>
        ((r.2.client, r.1.1.1), spendPhaseEquiv r.2.phase))
      (encProd encQ (encACTSpendEntry n)) (encProd encBase encSpendPhaseSum) :=
    ((by fun_prop : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTSpendEntry n => (r.2.client, r.1.1.1))
      _ encBase)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTSpendEntry n => r.2.phase)
        _ encSpendPhase).of_enc_eq fun _ => rfl)
  have hres : ComputableInPolyTime
      (fun p : (Fin (n + 1) × Fin (n + 1)) × Option ACTSpendResult =>
        some (ACTOutput.spendResult (n := n) p.2))
      (encProd encBase (encOption encACTSpendResult)) (actPartyPort n).reply :=
    ((ComputableInPolyTime.optionSome _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInl _ _).comp (ComputableInPolyTime.snd _ _))))) :
      ComputableInPolyTime
        (fun p : (Fin (n + 1) × Fin (n + 1)) × Option ACTSpendResult =>
          (some (Sum.inr (Sum.inr (Sum.inr (Sum.inl p.2)))) : Option (ACTOutSum n)))
        (encProd encBase (encOption encACTSpendResult)) (encOption (encACTOutSum n))).of_enc_eq
      fun _ => rfl
  have hcondD : ComputableInPolyTime
      (fun p : (Fin (n + 1) × Fin (n + 1)) × Option ACTSpendResult =>
        decide ((p.1.1 == p.1.2) = true))
      (encProd encBase (encOption encACTSpendResult)) encBool :=
    (hfeq.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have h3 := ComputableInPolyTime.ite_decide hcondD hres (ComputableInPolyTime.const none)
  have hsome : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × ACTState n) × ℕ) × ACTSpendEntry n =>
        match r.2.phase with
        | .finalized res? =>
          if r.2.client == r.1.1.1 then some (ACTOutput.spendResult res?) else none
        | _ => none)
      (encProd encQ (encACTSpendEntry n)) (actPartyPort n).reply :=
    ((computable_sum3 (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none) h3).comp hun).of_enc_eq fun ⟨_, ⟨ph, _⟩⟩ => by
        cases ph <;> rfl
  have hstQ : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × ℕ => q.1.2) encQ (encACTState n) := by fun_prop
  refine ((ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × ACTState n) × ℕ) (e : ACTSpendEntry n) =>
      match e.phase with
      | .finalized res? => if e.client == q.1.1 then some (ACTOutput.spendResult res?) else none
      | _ => none) hget
    (ComputableInPolyTime.const (encOut := (actPartyPort n).reply)
      (none : Option (ACTOutput n))) hsome).prod hstQ).of_enc_eq fun q => ?_
  cases q.1.2.spendReqs[q.2]? with
  | none => rfl
  | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl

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

private theorem computable_act_unpack (n : ℕ) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × ACTInput) × ACTState n => ((p.1.1, p.2), actInputEquiv p.1.2))
      (encProd (actPartyPort n).query (encACTState n))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encACTState n)) encACTInSum) :=
  (((ComputableInPolyTime.fst (encFinEnum (Fin (n + 1))) (actInputPort n).query).comp
    (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
    (((ComputableInPolyTime.snd (encFinEnum (Fin (n + 1))) (actInputPort n).query).comp
      (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl)

private theorem computable_factOnInput_issuer (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × ACTInput) × ACTState n =>
        factOnInput maxCredit ctxBound 0 p.1.2 p.2)
      (encProd (actPartyPort n).query (encACTState n))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let encBase := encProd (encFinEnum (Fin (n + 1))) (encACTState n)
  let encRes := encProd (actPartyPort n).reply (encACTState n)
  have hstU : ComputableInPolyTime (fun q : (Fin (n + 1) × ACTState n) × Unit => q.1.2)
      (encProd encBase encUnit) (encACTState n) := by fun_prop
  have hpi : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × Unit => (q.1.2.nextPendingIssue, q.1.2))
      (encProd encBase encUnit) encRes :=
    ((computable_actNextPendingIssue n).comp hstU).prod hstU
  have hps : ComputableInPolyTime
      (fun q : (Fin (n + 1) × ACTState n) × Unit => (q.1.2.nextPendingSpend, q.1.2))
      (encProd encBase encUnit) encRes :=
    ((computable_actNextPendingSpend n).comp hstU).prod hstU
  refine ((computable_act_sum8
    (eg := encBase) (ed := encRes)
    (f₁ := fun b _ => (none, b.2)) (f₂ := fun b _ => (none, b.2))
    (f₃ := fun b _ => (none, b.2)) (f₄ := fun b _ => (none, b.2))
    (f₅ := fun b _ => (b.2.nextPendingIssue, b.2))
    (f₆ := fun b p => factOnInput maxCredit ctxBound 0 (.issueDecide p.1 p.2) b.2)
    (f₇ := fun b _ => (b.2.nextPendingSpend, b.2))
    (f₈ := fun b p => factOnInput maxCredit ctxBound 0 (.spendRefund p.1 p.2) b.2)
    (computable_act_noop n (encProd encBits encNat)) (computable_act_noop n encNat)
    (computable_act_noop n (encProd encNat (encProd encBits encNat))) (computable_act_noop n encNat)
    hpi (computable_act_issueDecide n (maxCredit := maxCredit) (ctxBound := ctxBound))
    hps (computable_act_spendRefund n (ctxBound := ctxBound) hmax)).comp
      (computable_act_unpack n)).of_enc_eq fun ⟨⟨_, x⟩, _⟩ => by
    cases x <;> rfl

private theorem computable_factOnInput_client (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × ACTInput) × ACTState n =>
        Sum.elim
          (fun (q : List Bool × ℕ) => if decide (q.1.length ≤ ctxBound p.2.secParam) &&
              decide (1 ≤ q.2 ∧ q.2 < maxCredit p.2.secParam) then
            (some (ACTOutput.issueId p.2.issueReqs.length),
              { p.2 with issueReqs := p.2.issueReqs ++
                  [{ phase := .pending q.1 q.2, client := p.1.1 }] })
            else (none, p.2))
          (Sum.elim
            (fun (r : ℕ) => (match p.2.issueReqs[r]? with
              | some { phase := .finalized nid?, client } =>
                if client == p.1.1 then some (ACTOutput.issueResult nid?) else none
              | _ => none, p.2))
            (Sum.elim
              (fun (q : ℕ × List Bool × ℕ) => if decide (q.2.1.length ≤ ctxBound p.2.secParam) then
                match p.2.noteOf p.1.1 q.1 q.2.1 with
                | some note =>
                  if note.canSpend (maxCredit p.2.secParam) q.2.2 then
                    (some (ACTOutput.spendId p.2.spendReqs.length),
                      { p.2 with spendReqs := p.2.spendReqs ++
                        [{ phase := .pending q.1 q.2.1 q.2.2, client := p.1.1 }] })
                  else (none, p.2)
                | none => (none, p.2)
                else (none, p.2))
              (Sum.elim
                (fun (s : ℕ) => (match p.2.spendReqs[s]? with
                  | some { phase := .finalized res?, client } =>
                    if client == p.1.1 then some (ACTOutput.spendResult res?) else none
                  | _ => none, p.2))
                (Sum.elim (fun _ => (none, p.2)) (Sum.elim (fun _ => (none, p.2))
                  (Sum.elim (fun _ => (none, p.2)) (fun _ => (none, p.2))))))))
          (actInputEquiv p.1.2))
      (encProd (actPartyPort n).query (encACTState n))
      (encProd (actPartyPort n).reply (encACTState n)) :=
  (computable_act_sum8
    (eg := encProd (encFinEnum (Fin (n + 1))) (encACTState n))
    (ed := encProd (actPartyPort n).reply (encACTState n))
    (f₁ := fun b (p : List Bool × ℕ) => if decide (p.1.length ≤ ctxBound b.2.secParam) &&
        decide (1 ≤ p.2 ∧ p.2 < maxCredit b.2.secParam) then
      (some (ACTOutput.issueId b.2.issueReqs.length),
        { b.2 with issueReqs := b.2.issueReqs ++ [{ phase := .pending p.1 p.2, client := b.1 }] })
      else (none, b.2))
    (f₂ := fun b (r : ℕ) => (match b.2.issueReqs[r]? with
      | some { phase := .finalized nid?, client } =>
        if client == b.1 then some (ACTOutput.issueResult nid?) else none
      | _ => none, b.2))
    (f₃ := fun b (p : ℕ × List Bool × ℕ) => if decide (p.2.1.length ≤ ctxBound b.2.secParam) then
      match b.2.noteOf b.1 p.1 p.2.1 with
      | some note =>
        if note.canSpend (maxCredit b.2.secParam) p.2.2 then
          (some (ACTOutput.spendId b.2.spendReqs.length),
            { b.2 with spendReqs := b.2.spendReqs ++
              [{ phase := .pending p.1 p.2.1 p.2.2, client := b.1 }] })
        else (none, b.2)
      | none => (none, b.2)
      else (none, b.2))
    (f₄ := fun b (s : ℕ) => (match b.2.spendReqs[s]? with
      | some { phase := .finalized res?, client } =>
        if client == b.1 then some (ACTOutput.spendResult res?) else none
      | _ => none, b.2))
    (f₅ := fun b _ => (none, b.2)) (f₆ := fun b _ => (none, b.2))
    (f₇ := fun b _ => (none, b.2)) (f₈ := fun b _ => (none, b.2))
    (computable_act_issueReq n hmax hctx) (computable_act_pollIssue n)
    (computable_act_spendReq n hmax hctx) (computable_act_pollSpend n)
    (computable_act_noop n encUnit) (computable_act_noop n (encProd encNat encBool))
    (computable_act_noop n encUnit)
    (computable_act_noop n (encProd encNat (encOption encNat)))).comp (computable_act_unpack n)

private theorem computable_factOnInput (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × ACTInput) × ACTState n =>
        factOnInput maxCredit ctxBound p.1.1 p.1.2 p.2)
      (encProd (actPartyPort n).query (encACTState n))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  have hzero : ComputableInPolyTime
      (fun p : (Fin (n + 1) × ACTInput) × ACTState n => decide (p.1.1 = 0))
      (encProd (actPartyPort n).query (encACTState n)) encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin (n + 1) => decide (i = 0))
      (encIn := encFinEnum (Fin (n + 1))) (encOut := encBool)).comp
      ((ComputableInPolyTime.fst (encFinEnum (Fin (n + 1))) (actInputPort n).query).comp
        (ComputableInPolyTime.fst _ _))
  refine (ComputableInPolyTime.ite_decide hzero
    (computable_factOnInput_issuer n (ctxBound := ctxBound) hmax)
    (computable_factOnInput_client n hmax hctx)).of_enc_eq fun ⟨⟨i, x⟩, s⟩ => ?_
  by_cases hi : i = 0 <;> cases x <;> simp only [hi, ↓reduceIte, factOnInput]
  all_goals try rfl
  · rename_i rid
    congr 1
    dsimp only [actInputEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    cases s.issueReqs[rid]? with
    | none => rfl
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ | decided _ _ _ => rfl
      | finalized _ => dsimp only; split_ifs <;> rfl
  · rename_i sid
    congr 1
    dsimp only [actInputEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    cases s.spendReqs[sid]? with
    | none => rfl
    | some e =>
      rcases e with ⟨ph, cl⟩
      cases ph with
      | pending _ _ _ | decided _ _ _ _ => rfl
      | finalized _ => dsimp only; split_ifs <;> rfl

private theorem computable_act_deliverIssue_decided (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
        if p.2.1 && decide (1 ≤ p.2.2.2 ∧ p.2.2.2 < maxCredit p.1.1.1.secParam) then
          let nid := 2 * p.1.1.2
          let note : ACTNote n :=
            { id := nid, owner := actOwnerOf p.1.1.1.corrupt p.1.2,
              credit := p.2.2.2, refund := 0, ctx := p.2.2.1 }
          ({ p.1.1.1 with
            totalGranted := p.1.1.1.totalGranted + p.2.2.2
            issueReqs := p.1.1.1.issueReqs.set p.1.1.2 ⟨.finalized (some nid), p.1.2⟩
            notes := note :: p.1.1.1.notes } : ACTState n)
        else
          { p.1.1.1 with
            issueReqs := p.1.1.1.issueReqs.set p.1.1.2 ⟨.finalized none, p.1.2⟩ })
      (encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
        (encProd encBool (encProd encBits encNat)))
      (encACTState n) := by
  let encD := encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
    (encProd encBool (encProd encBits encNat))
  have hsec : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => p.1.1.1.secParam)
      encD encUnary := by fun_prop
  have hamt : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => p.2.2.2)
      encD encNat := by fun_prop
  have hrid : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => p.1.1.2)
      encD encNat := by fun_prop
  have hnid : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => 2 * p.1.1.2)
      encD encNat :=
    (ComputableInPolyTime.binary_add' hrid hrid).of_enc_eq fun p => congrArg encNat (by omega)
  have hcond : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
        decide ((p.2.1 && decide (1 ≤ p.2.2.2 ∧ p.2.2.2 < maxCredit p.1.1.1.secParam)) = true))
      encD encBool :=
    (ComputableInPolyTime.bool_and.comp
      ((by fun_prop : ComputableInPolyTime
        (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => p.2.1)
        encD encBool).prod
        (ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hamt).prod
            (ComputableInPolyTime.binary_lt' hamt (hmax.comp hsec)))))).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hown := (computable_actOwnerOf n).comp (by fun_prop : ComputableInPolyTime
    (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
      (p.1.1.1.corrupt, p.1.2)) encD _)
  have hctxD : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => p.2.2.1)
      encD encBits := by fun_prop
  have hnote := encACTNote_mk_polyTime n hnid hown hamt (ComputableInPolyTime.const 0) hctxD
  have hphT : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
        ACTIssuePhase.finalized (some (2 * p.1.1.2))) encD encIssuePhase :=
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.optionSome encNat).comp hnid)) : ComputableInPolyTime
        (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) =>
          (Sum.inr (Sum.inr (some (2 * p.1.1.2))) : ACTIssuePhaseSum))
        encD encIssuePhaseSum).of_enc_eq fun _ => rfl
  have hirD : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => p.1.1.1.issueReqs)
      encD (encList (encACTIssueEntry n)) := by fun_prop
  have hclD : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Bool × List Bool × ℕ) => p.1.2)
      encD (encFinEnum (Fin (n + 1))) := by fun_prop
  have hsetT := computable_actSet_bin (encACTIssueEntry n) hirD hrid
    (encACTIssueEntry_mk_polyTime n hphT hclD)
  have hsetF := computable_actSet_bin (encACTIssueEntry n) hirD hrid
    (encACTIssueEntry_mk_polyTime n (ComputableInPolyTime.const (ACTIssuePhase.finalized none))
      hclD)
  exact ComputableInPolyTime.ite_decide hcond
    (encACTState_mk_polyTime n hsec (by fun_prop)
      (ComputableInPolyTime.binary_add' (by fun_prop) hamt) (by fun_prop) hsetT (by fun_prop)
      (ComputableInPolyTime.cons' hnote (by fun_prop)))
    (encACTState_mk_polyTime n hsec (by fun_prop) (by fun_prop) (by fun_prop) hsetF
      (by fun_prop) (by fun_prop))

private theorem computable_act_deliverIssue (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : ACTState n × ℕ => factOnBackdoor maxCredit (.deliverIssue p.2) p.1)
      (encProd (encACTState n) encNat)
      (encProd (actBackPort n).reply (encACTState n)) := by
  let encP := encProd (encACTState n) encNat
  let encBase := encProd encP (encFinEnum (Fin (n + 1)))
  have hget : ComputableInPolyTime (fun p : ACTState n × ℕ => p.1.issueReqs[p.2]?)
      encP (encOption (encACTIssueEntry n)) :=
    computable_actGet?_bin (encACTIssueEntry n) (by fun_prop) (by fun_prop)
  have hun : ComputableInPolyTime
      (fun r : (ACTState n × ℕ) × ACTIssueEntry n => ((r.1, r.2.client), issuePhaseEquiv r.2.phase))
      (encProd encP (encACTIssueEntry n)) (encProd encBase encIssuePhaseSum) :=
    ((ComputableInPolyTime.fst _ _).prod (by fun_prop)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : (ACTState n × ℕ) × ACTIssueEntry n => r.2.phase) _ encIssuePhase).of_enc_eq
        fun _ => rfl)
  have hkeep1 : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (List Bool × ℕ) => p.1.1.1)
      (encProd encBase (encProd encBits encNat)) (encACTState n) := by fun_prop
  have hkeep3 : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × Option ℕ => p.1.1.1)
      (encProd encBase (encOption encNat)) (encACTState n) := by fun_prop
  have hstP : ComputableInPolyTime (fun p : ACTState n × ℕ => p.1) encP (encACTState n) := by
    fun_prop
  have hsome : ComputableInPolyTime
      (fun r : (ACTState n × ℕ) × ACTIssueEntry n =>
        match r.2.phase with
        | .decided acc c a =>
          if acc && decide (1 ≤ a ∧ a < maxCredit r.1.1.secParam) then
            let nid := 2 * r.1.2
            { r.1.1 with
              totalGranted := r.1.1.totalGranted + a
              issueReqs := r.1.1.issueReqs.set r.1.2 ⟨.finalized (some nid), r.2.client⟩
              notes := { id := nid, owner := actOwnerOf r.1.1.corrupt r.2.client,
                         credit := a, refund := 0, ctx := c } :: r.1.1.notes }
          else { r.1.1 with issueReqs := r.1.1.issueReqs.set r.1.2 ⟨.finalized none, r.2.client⟩ }
        | _ => r.1.1)
      (encProd encP (encACTIssueEntry n)) (encACTState n) :=
    ((computable_sum3 hkeep1 (computable_act_deliverIssue_decided n hmax)
      hkeep3).comp hun).of_enc_eq fun ⟨⟨_, _⟩, ⟨ph, _⟩⟩ => by cases ph <;> rfl
  have hst := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ACTState n × ℕ) (e : ACTIssueEntry n) =>
      match e.phase with
      | .decided acc c a =>
        if acc && decide (1 ≤ a ∧ a < maxCredit p.1.secParam) then
          let nid := 2 * p.2
          { p.1 with
            totalGranted := p.1.totalGranted + a
            issueReqs := p.1.issueReqs.set p.2 ⟨.finalized (some nid), e.client⟩
            notes := { id := nid, owner := actOwnerOf p.1.corrupt e.client,
                       credit := a, refund := 0, ctx := c } :: p.1.notes }
        else { p.1 with issueReqs := p.1.issueReqs.set p.2 ⟨.finalized none, e.client⟩ }
      | _ => p.1) hget hstP hsome
  refine ((ComputableInPolyTime.const (encOut := (actBackPort n).reply)
    (ACTBackR.ack (n := n))).prod hst).of_enc_eq fun p => ?_
  congr 1; dsimp only [factOnBackdoor]
  cases p.1.issueReqs[p.2]? with
  | none => rfl
  | some e =>
    rcases e with ⟨ph, cl⟩
    cases ph with
    | pending _ _ | finalized _ => rfl
    | decided acc c a => dsimp only [Option.elim_some]; split_ifs <;> rfl

private abbrev ACTSpendDecidedCtx (n : ℕ) : Type :=
  ((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)

private abbrev ACTSpendFoundCtx (n : ℕ) : Type :=
  (ACTSpendDecidedCtx n × ℕ) × (ACTNote n × ℕ)

private theorem computable_act_settleSpendOnNote_cond (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun q : ACTSpendFoundCtx n =>
        decide ((q.2.1.canSpend (maxCredit q.1.1.1.1.1.secParam) q.1.1.2.2.2.2 &&
          decide (q.1.2 < maxCredit q.1.1.1.1.1.secParam)) = true))
      (encProd (encProd (encProd (encProd (encProd (encACTState n) encNat)
        (encFinEnum (Fin (n + 1))))
        (encProd (encOption encNat) (encProd encNat (encProd encBits encNat)))) encNat)
        (encProd (encACTNote n) encUnary))
      encBool := by
  let encD := encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
    (encProd (encOption encNat) (encProd encNat (encProd encBits encNat)))
  let encF := encProd (encProd encD encNat) (encProd (encACTNote n) encUnary)
  have hmaxC := hmax.comp (by fun_prop :
    ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.1.1.1.secParam) encF encUnary)
  have hdeb : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.2.2.2.2) encF encNat :=
    by fun_prop
  have href : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.2) encF encNat := by fun_prop
  have holdF : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.2.1) encF (encACTNote n) :=
    by fun_prop
  have hcan := (computable_actNote_canSpend n).comp ((hmaxC.prod hdeb).prod holdF)
  exact (ComputableInPolyTime.bool_and.comp
    (hcan.prod (ComputableInPolyTime.binary_lt' href hmaxC))).of_enc_eq fun _ => by simp

private theorem computable_act_settleSpendOnNote (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun q : ACTSpendFoundCtx n =>
        q.1.1.1.1.1.settleSpendOnNote maxCredit q.1.1.1.1.2 q.1.1.1.2 q.1.1.2.2.2.1
          q.1.1.2.2.2.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encProd (encProd (encACTState n) encNat)
        (encFinEnum (Fin (n + 1))))
        (encProd (encOption encNat) (encProd encNat (encProd encBits encNat)))) encNat)
        (encProd (encACTNote n) encUnary))
      (encACTState n) := by
  let encD := encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
    (encProd (encOption encNat) (encProd encNat (encProd encBits encNat)))
  let encF := encProd (encProd encD encNat) (encProd (encACTNote n) encUnary)
  have hsid : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.1.1.2) encF encNat :=
    by fun_prop
  have hdeb : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.2.2.2.2) encF encNat :=
    by fun_prop
  have href : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.2) encF encNat := by fun_prop
  have hnid : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => 2 * q.1.1.1.1.2 + 1)
      encF encNat :=
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hsid hsid)
      (ComputableInPolyTime.const 1)).of_enc_eq fun _ => congrArg encNat (by omega)
  have hown := (computable_actOwnerOf n).comp (by fun_prop :
    ComputableInPolyTime (fun q : ACTSpendFoundCtx n => (q.1.1.1.1.1.corrupt, q.1.1.1.2)) encF _)
  have hnewCr : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.2.1.balance - q.1.1.2.2.2.2)
      encF encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop)) hdeb
  have hnewNote := encACTNote_mk_polyTime n hnid hown hnewCr href (by fun_prop :
    ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.2.2.2.1) encF encBits)
  have hphT : ComputableInPolyTime (fun q : ACTSpendFoundCtx n =>
      ACTSpendPhase.finalized (some ⟨2 * q.1.1.1.1.2 + 1, q.1.2⟩)) encF encSpendPhase :=
    ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.optionSome encACTSpendResult).comp
        (encACTSpendResult_mk_polyTime hnid href))) : ComputableInPolyTime
      (fun q : ACTSpendFoundCtx n =>
        (Sum.inr (Sum.inr (some ⟨2 * q.1.1.1.1.2 + 1, q.1.2⟩)) : ACTSpendPhaseSum))
      encF encSpendPhaseSum).of_enc_eq fun _ => rfl
  have hsrF : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.1.1.1.spendReqs)
      encF (encList (encACTSpendEntry n)) := by fun_prop
  have hclF : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.1.2)
      encF (encFinEnum (Fin (n + 1))) := by fun_prop
  have hsetT := computable_actSet_bin (encACTSpendEntry n) hsrF hsid
    (encACTSpendEntry_mk_polyTime n hphT hclF)
  have hsetF := computable_actSet_bin (encACTSpendEntry n) hsrF hsid
    (encACTSpendEntry_mk_polyTime n (ComputableInPolyTime.const (ACTSpendPhase.finalized none))
      hclF)
  have hnotes := ComputableInPolyTime.listSetWithInput (encACTNote n)
    (by fun_prop : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.1.1.1.1.1.notes)
      encF (encList (encACTNote n)))
    (by fun_prop : ComputableInPolyTime (fun q : ACTSpendFoundCtx n => q.2.2) encF encUnary)
    hnewNote
  exact ComputableInPolyTime.ite_decide (computable_act_settleSpendOnNote_cond n hmax)
    (encACTState_mk_polyTime n (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.binary_add' (by fun_prop) href)
      (ComputableInPolyTime.binary_add' (by fun_prop) hdeb) (by fun_prop) hsetT hnotes)
    (encACTState_mk_polyTime n (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) hsetF (by fun_prop))

private theorem computable_act_settleSpend (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ) =>
        p.1.1.1.settleSpend maxCredit p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
        (encProd (encOption encNat) (encProd encNat (encProd encBits encNat))))
      (encACTState n) := by
  let encD := encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
    (encProd (encOption encNat) (encProd encNat (encProd encBits encNat)))
  let encR := encProd encD encNat
  have hrejD : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ) =>
        p.1.1.1.settleSpend maxCredit p.1.1.2 p.1.2 none 0 [] 0) encD (encACTState n) :=
    encACTState_mk_polyTime n (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
      (computable_actSet_bin (encACTSpendEntry n) (by fun_prop) (by fun_prop)
        (encACTSpendEntry_mk_polyTime n (ComputableInPolyTime.const (ACTSpendPhase.finalized none))
          (by fun_prop))) (by fun_prop)
  have hownR := (computable_actOwnerOf n).comp (by fun_prop : ComputableInPolyTime
    (fun q : (((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)) × ℕ =>
      (q.1.1.1.1.corrupt, q.1.1.2)) encR _)
  have hctxR : ComputableInPolyTime
      (fun q : (((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)) × ℕ =>
        q.1.2.2.2.1) encR encBits := by fun_prop
  have hfind := (computable_findACTNoteIdx n).comp
    ((by fun_prop : ComputableInPolyTime
      (fun q : (((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)) × ℕ =>
        q.1.1.1.1.notes) encR _).prod
      ((by fun_prop : ComputableInPolyTime
        (fun q : (((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)) × ℕ =>
          q.1.2.2.1) encR encNat).prod (hownR.prod hctxR)))
  have hsomeR : ComputableInPolyTime
      (fun q : (((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)) × ℕ =>
        q.1.1.1.1.settleSpend maxCredit q.1.1.1.2 q.1.1.2 (some q.2)
          q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) encR (encACTState n) :=
    (ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)) × ℕ)
        (nf : ACTNote n × ℕ) =>
        q.1.1.1.1.settleSpendOnNote maxCredit q.1.1.1.2 q.1.1.2
          q.1.2.2.2.1 q.1.2.2.2.2 q.2 nf.1 nf.2)
      hfind (hrejD.comp (ComputableInPolyTime.fst _ _))
      (computable_act_settleSpendOnNote n hmax)).of_enc_eq fun q => by
        simp only [Function.comp_apply, ACTState.settleSpend]
        cases findACTNoteIdx q.1.1.1.1.notes q.1.2.2.1
          (actOwnerOf q.1.1.1.1.corrupt q.1.1.2) q.1.2.2.2.1 <;> rfl
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ)) (r : ℕ) =>
      p.1.1.1.settleSpend maxCredit p.1.1.2 p.1.2 (some r) p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (by fun_prop : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (Option ℕ × ℕ × List Bool × ℕ) => p.2.1)
      encD (encOption encNat))
    hrejD hsomeR).of_enc_eq fun p => by cases p.2.1 <;> rfl

private theorem computable_act_deliverSpend (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : ACTState n × ℕ => factOnBackdoor maxCredit (.deliverSpend p.2) p.1)
      (encProd (encACTState n) encNat)
      (encProd (actBackPort n).reply (encACTState n)) := by
  let encP := encProd (encACTState n) encNat
  let encBase := encProd encP (encFinEnum (Fin (n + 1)))
  have hget : ComputableInPolyTime (fun p : ACTState n × ℕ => p.1.spendReqs[p.2]?)
      encP (encOption (encACTSpendEntry n)) :=
    computable_actGet?_bin (encACTSpendEntry n) (by fun_prop) (by fun_prop)
  have hun : ComputableInPolyTime
      (fun r : (ACTState n × ℕ) × ACTSpendEntry n => ((r.1, r.2.client), spendPhaseEquiv r.2.phase))
      (encProd encP (encACTSpendEntry n)) (encProd encBase encSpendPhaseSum) :=
    ((ComputableInPolyTime.fst _ _).prod (by fun_prop)).prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : (ACTState n × ℕ) × ACTSpendEntry n => r.2.phase) _ encSpendPhase).of_enc_eq
        fun _ => rfl)
  have hkeep1 : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × (ℕ × List Bool × ℕ) => p.1.1.1)
      (encProd encBase (encProd encNat (encProd encBits encNat))) (encACTState n) := by fun_prop
  have hkeep3 : ComputableInPolyTime
      (fun p : ((ACTState n × ℕ) × Fin (n + 1)) × Option ACTSpendResult => p.1.1.1)
      (encProd encBase (encOption encACTSpendResult)) (encACTState n) := by fun_prop
  have hstP : ComputableInPolyTime (fun p : ACTState n × ℕ => p.1) encP (encACTState n) := by
    fun_prop
  have hsome : ComputableInPolyTime
      (fun r : (ACTState n × ℕ) × ACTSpendEntry n =>
        match r.2.phase with
        | .decided r? nid c d => r.1.1.settleSpend maxCredit r.1.2 r.2.client r? nid c d
        | _ => r.1.1)
      (encProd encP (encACTSpendEntry n)) (encACTState n) :=
    ((computable_sum3 hkeep1 (computable_act_settleSpend n hmax)
      hkeep3).comp hun).of_enc_eq fun ⟨⟨_, _⟩, ⟨ph, _⟩⟩ => by cases ph <;> rfl
  have hst := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ACTState n × ℕ) (e : ACTSpendEntry n) =>
      match e.phase with
      | .decided r? nid c d => p.1.settleSpend maxCredit p.2 e.client r? nid c d
      | _ => p.1) hget hstP hsome
  refine ((ComputableInPolyTime.const (encOut := (actBackPort n).reply)
    (ACTBackR.ack (n := n))).prod hst).of_enc_eq fun p => ?_
  congr 1; dsimp only [factOnBackdoor]
  cases p.1.spendReqs[p.2]? with
  | none => rfl
  | some e => rcases e with ⟨ph, cl⟩; cases ph <;> rfl

private theorem computable_factOnBackdoor (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun p : ACTBackQ × ACTState n => factOnBackdoor maxCredit p.1 p.2)
      (encProd (actBackPort n).query (encACTState n))
      (encProd (actBackPort n).reply (encACTState n)) := by
  have hsnap : ComputableInPolyTime
      (fun s : ACTState n => ACTBackR.snapshot s.openIssueViews s.openSpendViews)
      (encACTState n) (actBackPort n).reply :=
    ((ComputableInPolyTime.sumInl _ encUnit).comp
      ((computable_actOpenIssueViews n).prod (computable_actOpenSpendViews n))).of_enc_eq
      fun _ => rfl
  let bPoll : ACTState n → Unit → ACTBackR n × ACTState n :=
    fun s _ => factOnBackdoor maxCredit .poll s
  let bI : ACTState n → ℕ → ACTBackR n × ACTState n :=
    fun s r => factOnBackdoor maxCredit (.deliverIssue r) s
  let bS : ACTState n → ℕ → ACTBackR n × ACTState n :=
    fun s sid => factOnBackdoor maxCredit (.deliverSpend sid) s
  have hpoll : ComputableInPolyTime (fun p : ACTState n × Unit => bPoll p.1 p.2)
      (encProd (encACTState n) encUnit) (encProd (actBackPort n).reply (encACTState n)) :=
    (hsnap.comp (by fun_prop)).prod (by fun_prop)
  have hswap : ComputableInPolyTime
      (fun p : ACTBackQ × ACTState n => (p.2, actBackQEquiv p.1))
      (encProd (actBackPort n).query (encACTState n))
      (encProd (encACTState n) (encSum encUnit (encSum encNat encNat))) :=
    (ComputableInPolyTime.snd _ _).prod ((ComputableInPolyTime.fst _ _).of_enc_eq fun _ => rfl)
  have hsum := (computable_sum3 hpoll (computable_act_deliverIssue n hmax)
    (computable_act_deliverSpend n hmax)).comp hswap
  refine hsum.of_enc_eq fun ⟨q, _⟩ => ?_
  cases q <;> rfl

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
