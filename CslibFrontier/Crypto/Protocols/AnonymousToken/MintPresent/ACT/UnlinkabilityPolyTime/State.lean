/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.PolyTimeEncoding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.Unlinkability.Hops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Word-Level State Encodings, Invariant Growth, and Simulation Runner for `ACT-UNLINK`

Provides the bit-string state encodings for `ActUnlinkSimState wordActCarriers`, the unified
word-level stateful oracle handler `actUnlinkSimHandlerWord` wrapping `actUnlinkSimStep`, the
shared per-step invariant and additive state-growth bound, and the unified oracle-PPT runner
`runActUnlinkSimWord` shared by both the `SecretOpeningZK` distinguisher (`actUnlinkZKDistWord`)
and the adaptive multi-commitment adversary (`actUnlinkHideProgWord`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.encActUnlinkSimIss`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActUnlinkSimPool`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActUnlinkSimSpend`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkSimSlotStatusEquiv`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActUnlinkSimSlotStatus`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActUnlinkSimSlot`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActUnlinkSimPair`,
  `Cslib.Crypto.AnonymousToken.MintPresent.encActUnlinkSimState`: framed bit-string encodings for
  the opening-free `ACT-UNLINK` simulation state.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkSimHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.runActUnlinkSimWord`: unified word-level `ACT-UNLINK`
  oracle handler and hidden-bit runner parameterized by commitment and proving callbacks.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_actUnlinkSimHandlerWord`: uniform strict
  oracle-PPT certificate for `actUnlinkSimHandlerWord`.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPTOn_runActUnlinkSimWord`: uniform strict
  oracle-PPT certificate for `runActUnlinkSimWord`.
* `Cslib.Crypto.AnonymousToken.MintPresent.runActUnlinkSimWord_isQueryBounded`: external query
  bound for `runActUnlinkSimWord`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. State encodings and polynomial-time case combinators -/

section StateEncodings

/-- Framed encoding of `ActUnlinkSimIss wordActCarriers`. -/
enc_structure encActUnlinkSimIss : ActUnlinkSimIss wordActCarriers where
  cid : encNat, pk : encBits, initialCredits : encNat, ctxIss : encBits,
  nfSec : encBits, c : encBits

attribute [fun_prop] encActUnlinkSimIss_cid_polyTime encActUnlinkSimIss_pk_polyTime
  encActUnlinkSimIss_initialCredits_polyTime encActUnlinkSimIss_ctxIss_polyTime
  encActUnlinkSimIss_nfSec_polyTime encActUnlinkSimIss_c_polyTime
  encActUnlinkSimIss_mk_polyTime

/-- Framed encoding of `ActUnlinkSimPool wordActCarriers`. -/
enc_structure encActUnlinkSimPool : ActUnlinkSimPool wordActCarriers where
  pk : encBits, bal : encNat, tok : encActSimToken

attribute [fun_prop] encActUnlinkSimPool_pk_polyTime encActUnlinkSimPool_bal_polyTime
  encActUnlinkSimPool_tok_polyTime encActUnlinkSimPool_mk_polyTime

/-- Framed encoding of `ActUnlinkSimSpend wordActCarriers`. -/
enc_structure encActUnlinkSimSpend : ActUnlinkSimSpend wordActCarriers where
  pk : encBits, pend : encActSimPending

attribute [fun_prop] encActUnlinkSimSpend_pk_polyTime encActUnlinkSimSpend_pend_polyTime
  encActUnlinkSimSpend_mk_polyTime

/-- Equivalence identifying `ActUnlinkSimSlotStatus wordActCarriers` with a disjoint sum of
`ActSimToken` and `ActSimPending`. -/
def actUnlinkSimSlotStatusEquiv :
    ActUnlinkSimSlotStatus wordActCarriers ≃
      ActSimToken wordActCarriers ⊕ ActSimPending wordActCarriers where
  toFun
    | .live tok => .inl tok
    | .held pend => .inr pend
  invFun
    | .inl tok => .live tok
    | .inr pend => .held pend
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

/-- Framed encoding of `ActUnlinkSimSlotStatus wordActCarriers`. -/
abbrev encActUnlinkSimSlotStatus : ActUnlinkSimSlotStatus wordActCarriers ↪ List Bool :=
  encOfEquiv actUnlinkSimSlotStatusEquiv (encSum encActSimToken encActSimPending)

/-- Polynomial-time constructor `ActUnlinkSimSlotStatus.live`. -/
@[fun_prop]
theorem encActUnlinkSimSlotStatus_live_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActSimToken wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActSimToken) :
    ComputableInPolyTime (fun a => ActUnlinkSimSlotStatus.live (f a))
      encIn encActUnlinkSimSlotStatus :=
  (ComputableInPolyTime.of_eq (f := actUnlinkSimSlotStatusEquiv.symm)
    (encIn := encSum encActSimToken encActSimPending) (encOut := encActUnlinkSimSlotStatus)
    (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInl encActSimToken encActSimPending).comp hf)

/-- Polynomial-time constructor `ActUnlinkSimSlotStatus.held`. -/
@[fun_prop]
theorem encActUnlinkSimSlotStatus_held_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActSimPending wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActSimPending) :
    ComputableInPolyTime (fun a => ActUnlinkSimSlotStatus.held (f a))
      encIn encActUnlinkSimSlotStatus :=
  (ComputableInPolyTime.of_eq (f := actUnlinkSimSlotStatusEquiv.symm)
    (encIn := encSum encActSimToken encActSimPending) (encOut := encActUnlinkSimSlotStatus)
    (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInr encActSimToken encActSimPending).comp hf)

/-- Framed encoding of `ActUnlinkSimSlot wordActCarriers`. -/
enc_structure encActUnlinkSimSlot : ActUnlinkSimSlot wordActCarriers where
  status : encActUnlinkSimSlotStatus, bal0 : encNat, bal1 : encNat

attribute [fun_prop] encActUnlinkSimSlot_status_polyTime encActUnlinkSimSlot_bal0_polyTime
  encActUnlinkSimSlot_bal1_polyTime encActUnlinkSimSlot_mk_polyTime

/-- Framed encoding of `ActUnlinkSimPair wordActCarriers`. -/
enc_structure encActUnlinkSimPair : ActUnlinkSimPair wordActCarriers where
  pk : encBits, ctxIss : encBits, leftSlot : encActUnlinkSimSlot,
  rightSlot : encActUnlinkSimSlot

attribute [fun_prop] encActUnlinkSimPair_pk_polyTime encActUnlinkSimPair_ctxIss_polyTime
  encActUnlinkSimPair_leftSlot_polyTime encActUnlinkSimPair_rightSlot_polyTime
  encActUnlinkSimPair_mk_polyTime

/-- Framed encoding of `ActUnlinkSimState wordActCarriers`. -/
enc_structure encActUnlinkSimState : ActUnlinkSimState wordActCarriers where
  issPending : (encList (encSilentOption encActUnlinkSimIss)),
  pool : (encList (encSilentOption encActUnlinkSimPool)),
  spendPending : (encList (encSilentOption encActUnlinkSimSpend)),
  pairs : (encList encActUnlinkSimPair)

attribute [fun_prop] encActUnlinkSimState_issPending_polyTime encActUnlinkSimState_pool_polyTime
  encActUnlinkSimState_spendPending_polyTime encActUnlinkSimState_pairs_polyTime
  encActUnlinkSimState_mk_polyTime

/-- Slot-update helper on `ActUnlinkSimPair`. -/
def ActUnlinkSimPair.updateSlot {C : ActCarriers} (cp : ActUnlinkSimPair C)
    (slot : ACT.PairSlot) (ss : ActUnlinkSimSlot C) : ActUnlinkSimPair C :=
  match slot with
  | .left => { cp with leftSlot := ss }
  | .right => { cp with rightSlot := ss }

/-- `ActUnlinkSimPair.getSlot` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_getSlot {γ : Type} {encIn : γ ↪ List Bool}
    {fcp : γ → ActUnlinkSimPair wordActCarriers} {fslot : γ → ACT.PairSlot}
    (hcp : ComputableInPolyTime fcp encIn encActUnlinkSimPair)
    (hslot : ComputableInPolyTime fslot encIn encPairSlot) :
    ComputableInPolyTime (fun a => (fcp a).getSlot (fslot a)) encIn encActUnlinkSimSlot := by
  have hb : ComputableInPolyTime (fun a => pairSlotEquivBool (fslot a)) encIn encBool :=
    (ComputableInPolyTime.of_eq (f := pairSlotEquivBool) (encIn := encPairSlot)
      (encOut := encBool) fun _ => rfl).comp hslot
  have hcond : ComputableInPolyTime
      (fun a => if pairSlotEquivBool (fslot a) then (fcp a).rightSlot else (fcp a).leftSlot)
      encIn encActUnlinkSimSlot := by
    realize_ppt
  exact hcond.of_enc_eq fun a => by cases fslot a <;> rfl

/-- `ActUnlinkSimPair.updateSlot` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_updateSlot {γ : Type} {encIn : γ ↪ List Bool}
    {fcp : γ → ActUnlinkSimPair wordActCarriers} {fslot : γ → ACT.PairSlot}
    {fss : γ → ActUnlinkSimSlot wordActCarriers}
    (hcp : ComputableInPolyTime fcp encIn encActUnlinkSimPair)
    (hslot : ComputableInPolyTime fslot encIn encPairSlot)
    (hss : ComputableInPolyTime fss encIn encActUnlinkSimSlot) :
    ComputableInPolyTime (fun a => (fcp a).updateSlot (fslot a) (fss a))
      encIn encActUnlinkSimPair := by
  have hb : ComputableInPolyTime (fun a => pairSlotEquivBool (fslot a)) encIn encBool :=
    (ComputableInPolyTime.of_eq (f := pairSlotEquivBool) (encIn := encPairSlot)
      (encOut := encBool) fun _ => rfl).comp hslot
  have hcond : ComputableInPolyTime
      (fun a => if pairSlotEquivBool (fslot a) then { fcp a with rightSlot := fss a }
        else { fcp a with leftSlot := fss a })
      encIn encActUnlinkSimPair := by
    realize_ppt
  exact hcond.of_enc_eq fun a => by cases fslot a <;> rfl

private theorem isOraclePPTOn_slotStatusCases {Caller β : Type}
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {st : Caller → ActUnlinkSimSlotStatus wordActCarriers}
    {f : Caller → FunctionOracleComp Unit β}
    {onLive : Caller → ActSimToken wordActCarriers → FunctionOracleComp Unit β}
    {onHeld : Caller → ActSimPending wordActCarriers → FunctionOracleComp Unit β}
    (hst : ComputableInPolyTime st encIn encActUnlinkSimSlotStatus)
    (hLive : IsOraclePPTOn (encProd encIn encActSimToken) encOut fun p => onLive p.1 p.2)
    (hHeld : IsOraclePPTOn (encProd encIn encActSimPending) encOut fun p => onHeld p.1 p.2)
    (heq : ∀ a, f a = match st a with | .live tok => onLive a tok | .held pend => onHeld a pend) :
    IsOraclePPTOn encIn encOut f := by
  have hsum : ComputableInPolyTime (fun a => actUnlinkSimSlotStatusEquiv (st a))
      encIn (encSum encActSimToken encActSimPending) :=
    (ComputableInPolyTime.of_eq (f := actUnlinkSimSlotStatusEquiv)
      (encIn := encActUnlinkSimSlotStatus) (encOut := encSum encActSimToken encActSimPending)
      fun _ => rfl).comp hst
  exact (IsOraclePPTOn.sumElim hsum hLive hHeld).of_eq fun a => by
    rw [heq a]; cases st a <;> rfl

private theorem isOraclePPTOn_actUnlinkQueryCases {Caller β Op : Type} [DecidableEq Op]
    {encIn : Caller ↪ List Bool} {encOut : β ↪ List Bool}
    {q : Caller → ACT.UnlinkQuery wordActTypes}
    (hq : ComputableInPolyTime q encIn encActUnlinkQuery)
    {onIssueStart : Caller → List Bool → ℕ → List Bool → FunctionOracleComp Op β}
    {onIssueFinish : Caller → ℕ → ActIssueResponse (List Bool) → FunctionOracleComp Op β}
    {onSpend : Caller → ℕ → List Bool → ℕ → FunctionOracleComp Op β}
    {onFinalizeSpend : Caller → ℕ → ActSpendResponse (List Bool) → FunctionOracleComp Op β}
    {onPair : Caller → ℕ → ℕ → FunctionOracleComp Op β}
    {onPairSpend : Caller → ℕ → ACT.PairSlot → List Bool → ℕ → FunctionOracleComp Op β}
    {onPairFinalize : Caller → ℕ → ACT.PairSlot → ActSpendResponse (List Bool) →
      FunctionOracleComp Op β}
    (hIS : IsOraclePPTOn (encProd encIn (encProd encBits (encProd encNat encBits))) encOut
      fun p => onIssueStart p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hIF : IsOraclePPTOn (encProd encIn (encProd encNat encActIssueResponse)) encOut
      fun p => onIssueFinish p.1 p.2.1 p.2.2)
    (hSp : IsOraclePPTOn (encProd encIn (encProd encNat (encProd encBits encNat))) encOut
      fun p => onSpend p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hFS : IsOraclePPTOn (encProd encIn (encProd encNat encActSpendResponse)) encOut
      fun p => onFinalizeSpend p.1 p.2.1 p.2.2)
    (hPr : IsOraclePPTOn (encProd encIn (encProd encNat encNat)) encOut
      fun p => onPair p.1 p.2.1 p.2.2)
    (hPS : IsOraclePPTOn
      (encProd encIn (encProd encNat (encProd encPairSlot (encProd encBits encNat)))) encOut
      fun p => onPairSpend p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hPF : IsOraclePPTOn
      (encProd encIn (encProd encNat (encProd encPairSlot encActSpendResponse))) encOut
      fun p => onPairFinalize p.1 p.2.1 p.2.2.1 p.2.2.2) :
    IsOraclePPTOn encIn encOut fun a => match q a with
      | .issueStart pk c₀ ctxIss => onIssueStart a pk c₀ ctxIss
      | .issueFinish iid resp => onIssueFinish a iid resp
      | .spend tid chal debit => onSpend a tid chal debit
      | .finalizeSpend psid resp => onFinalizeSpend a psid resp
      | .pair tid0 tid1 => onPair a tid0 tid1
      | .pairSpend pid slot chal debit => onPairSpend a pid slot chal debit
      | .pairFinalize pid slot resp => onPairFinalize a pid slot resp := by
  have hsum : ComputableInPolyTime (fun a => actUnlinkQueryEquiv (q a))
      encIn encActUnlinkQuerySum :=
    (ComputableInPolyTime.of_eq (f := actUnlinkQueryEquiv) (encIn := encActUnlinkQuery)
      (encOut := encActUnlinkQuerySum) fun _ => rfl).comp hq
  exact (IsOraclePPTOn.sumElim hsum hIS
    (IsOraclePPTOn.sumElimSnd hIF
      (IsOraclePPTOn.sumElimSnd hSp
        (IsOraclePPTOn.sumElimSnd hFS
          (IsOraclePPTOn.sumElimSnd hPr
            (IsOraclePPTOn.sumElimSnd hPS hPF)))))).of_eq fun a => by cases q a <;> rfl

@[fun_prop]
private theorem encActUnlinkSimState_issPending_length_polyTime {γ : Type}
    {encIn : γ ↪ List Bool} {f : γ → ActUnlinkSimState wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActUnlinkSimState) :
    ComputableInPolyTime (fun a => (f a).issPending.length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encSilentOption encActUnlinkSimIss)).comp
      (encActUnlinkSimState_issPending_polyTime hf))

@[fun_prop]
private theorem encActUnlinkSimState_pool_length_polyTime {γ : Type}
    {encIn : γ ↪ List Bool} {f : γ → ActUnlinkSimState wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActUnlinkSimState) :
    ComputableInPolyTime (fun a => (f a).pool.length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encSilentOption encActUnlinkSimPool)).comp
      (encActUnlinkSimState_pool_polyTime hf))

@[fun_prop]
private theorem encActUnlinkSimState_spendPending_length_polyTime {γ : Type}
    {encIn : γ ↪ List Bool} {f : γ → ActUnlinkSimState wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActUnlinkSimState) :
    ComputableInPolyTime (fun a => (f a).spendPending.length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encSilentOption encActUnlinkSimSpend)).comp
      (encActUnlinkSimState_spendPending_polyTime hf))

@[fun_prop]
private theorem encActUnlinkSimState_pairs_length_polyTime {γ : Type}
    {encIn : γ ↪ List Bool} {f : γ → ActUnlinkSimState wordActCarriers}
    (hf : ComputableInPolyTime f encIn encActUnlinkSimState) :
    ComputableInPolyTime (fun a => (f a).pairs.length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encActUnlinkSimPair).comp
      (encActUnlinkSimState_pairs_polyTime hf))

private theorem isOraclePPTOn_of_option {α β γ : Type}
    {input : α ↪ List Bool} {payload : β ↪ List Bool} {output : γ ↪ List Bool}
    {opt : α → Option β} {f : α → FunctionOracleComp Unit γ}
    {onNone : α → FunctionOracleComp Unit γ} {onSome : α → β → FunctionOracleComp Unit γ}
    (hopt : ComputableInPolyTime opt input (encSilentOption payload))
    (hNone : IsOraclePPTOn input output onNone)
    (hSome : IsOraclePPTOn (encProd input payload) output (fun p => onSome p.1 p.2))
    (heq : ∀ a, f a = (opt a).elim (onNone a) (onSome a)) :
    IsOraclePPTOn input output f :=
  (IsOraclePPTOn.optionElim hopt hNone hSome).of_eq fun a => (heq a).symm

private theorem isOraclePPTOn_of_optionOption {α β γ : Type}
    {input : α ↪ List Bool} {payload : β ↪ List Bool} {output : γ ↪ List Bool}
    {opt : α → Option (Option β)} {f : α → FunctionOracleComp Unit γ}
    {onNone : α → FunctionOracleComp Unit γ} {onSome : α → β → FunctionOracleComp Unit γ}
    (hopt : ComputableInPolyTime opt input (encSilentOption (encSilentOption payload)))
    (hNone : IsOraclePPTOn input output onNone)
    (hSome : IsOraclePPTOn (encProd input payload) output (fun p => onSome p.1 p.2))
    (heq : ∀ a, f a = match opt a with | some (some b) => onSome a b | _ => onNone a) :
    IsOraclePPTOn input output f := by
  have hinner : IsOraclePPTOn (encProd input (encSilentOption payload)) output
      (fun p => p.2.elim (onNone p.1) (onSome p.1)) :=
    IsOraclePPTOn.optionElim (ComputableInPolyTime.snd input (encSilentOption payload))
      (hNone.preprocess (ComputableInPolyTime.fst input (encSilentOption payload)))
      (hSome.preprocess (((ComputableInPolyTime.fst input (encSilentOption payload)).comp
        (ComputableInPolyTime.fst _ payload)).prod (ComputableInPolyTime.snd _ payload)))
  exact (IsOraclePPTOn.optionElim (onSome := fun a o => o.elim (onNone a) (onSome a))
    hopt hNone hinner).of_eq fun a => by rw [heq a]; rcases opt a with _ | _ | b <;> rfl

end StateEncodings

/-! ### 2. Unified word-level handler and oracle-PPT certificate -/

section Handler

/-- Unified word-level stateful `ACT-UNLINK` handler wrapping `actUnlinkSimStep` with
`actUnlinkQueryDecoder` and `encodeActUnlinkReply`. -/
def actUnlinkSimHandlerWord (cfg : WordActConfig) (n : ℕ) (ck : List Bool) (b : Bool)
    (doCommit : ActComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool))
    (doIssueProve : ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool)))
    (doSpendProve : ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (req : Unit × List Bool) (st : ActUnlinkSimState wordActCarriers) :
    FunctionOracleComp Unit (List Bool × ActUnlinkSimState wordActCarriers) :=
  let q := actUnlinkQueryDecoder.decode req.2
  (fun p => (encodeActUnlinkReply q p.1, p.2)) <$>
    actUnlinkSimStep (cfg.toTyped n ck) b
      (ProbOracleComp.sample (cfg.nfSecretGen n))
      doCommit doIssueProve doSpendProve q st

private abbrev ActUnlinkStepCtx : Type :=
  ((ℕ × List Bool) × Bool) × ActUnlinkSimState wordActCarriers

private abbrev encActUnlinkStepCtx : ActUnlinkStepCtx ↪ List Bool :=
  encProd (encProd (encProd encUnary encBits) encBool) encActUnlinkSimState

private theorem isOraclePPTOn_actUnlinkSimStep_issueStart (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hCom : IsOraclePPTOn (encProd (encProd encUnary encBits) encActComMsg)
      (encProd encNat encBits) fun p => doCommit p.1.1 p.1.2 p.2)
    (hIss : IsOraclePPTOn
      (encProd (encProd encUnary encBits) (encProd encNat encActIssueStmt))
      (encSilentOption encBits) fun p => doIssueProve p.1.1 p.1.2 p.2.1 p.2.2) :
    IsOraclePPTOn (encProd encActUnlinkStepCtx (encProd encBits (encProd encNat encBits)))
      (encProd (encSilentOption (encProd encNat encActIssueRequest)) encActUnlinkSimState)
      (fun x => actUnlinkSimStep (cfg.toTyped x.1.1.1.1 x.1.1.1.2) x.1.1.2
        (ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1))
        (doCommit x.1.1.1.1 x.1.1.1.2) (doIssueProve x.1.1.1.1 x.1.1.1.2)
        (doSpendProve x.1.1.1.1 x.1.1.1.2) (.issueStart x.2.1 x.2.2.1 x.2.2.2) x.1.2) := by
  dsimp only [actUnlinkSimStep, WordActConfig.toTyped]
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.bind_with
    ((cfg.nfSecretGen_ppt.preprocess (by fun_prop)).isOraclePPTOn (Operation := Unit)) ?_
  refine IsOraclePPTOn.bind_with
    (hCom.preprocess (((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (by fun_prop : ComputableInPolyTime _ _ encBits)).prod (by realize_ppt))) ?_
  refine IsOraclePPTOn.bind_with
    (hIss.preprocess (((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (by fun_prop : ComputableInPolyTime _ _ encBits)).prod
      ((by fun_prop : ComputableInPolyTime _ _ encNat).prod (by realize_ppt)))) ?_
  refine IsOraclePPTOn.of_option_snd (by realize_ppt) (by realize_ppt)

private theorem isOraclePPTOn_actUnlinkSimStep_issueFinish (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))} :
    IsOraclePPTOn (encProd encActUnlinkStepCtx (encProd encNat encActIssueResponse))
      (encProd (encSilentOption encNat) encActUnlinkSimState)
      (fun x => actUnlinkSimStep (cfg.toTyped x.1.1.1.1 x.1.1.1.2) x.1.1.2
        (ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1))
        (doCommit x.1.1.1.1 x.1.1.1.2) (doIssueProve x.1.1.1.1 x.1.1.1.2)
        (doSpendProve x.1.1.1.1 x.1.1.1.2) (.issueFinish x.2.1 x.2.2) x.1.2) := by
  dsimp only [actUnlinkSimStep, WordActConfig.toTyped, WordSignatureScheme.toScheme]
  refine isOraclePPTOn_of_optionOption (payload := encActUnlinkSimIss)
    (opt := fun x => x.1.2.issPending[x.2.1]?)
    (onNone := fun x => pure (none, x.1.2))
    (onSome := fun x pi =>
      let iss' := x.1.2.issPending.set x.2.1 none
      if decide (x.2.2.amount = pi.initialCredits) &&
          cfg.sig.verify pi.pk
            (cfg.tag x.1.1.1.1 x.1.1.1.2 pi.c
              (actIssueAttr cfg.proofFreeIssue pi.initialCredits pi.ctxIss)) x.2.2.sig then
        let t := if cfg.proofFreeIssue then 0 else pi.initialCredits
        let xv := if cfg.proofFreeIssue then pi.initialCredits else 0
        let tok : ActSimToken wordActCarriers :=
          ⟨pi.cid, pi.ctxIss, pi.nfSec, t, xv, cfg.proofFreeIssue, pi.c, x.2.2.sig⟩
        pure (some x.1.2.pool.length,
          { x.1.2 with
            issPending := iss'
            pool := x.1.2.pool ++ [some ⟨pi.pk, pi.initialCredits, tok⟩] })
      else pure (none, { x.1.2 with issPending := iss' }))
    ?_ ?_ ?_
    (fun x => by rcases x.1.2.issPending[x.2.1]? with _ | _ | pi <;> rfl)
  · exact ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop)
  · realize_ppt
  · realize_ppt

private theorem isOraclePPTOn_actUnlinkSimStep_spend (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hCom : IsOraclePPTOn (encProd (encProd encUnary encBits) encActComMsg)
      (encProd encNat encBits) fun p => doCommit p.1.1 p.1.2 p.2)
    (hSp : IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux))))
      (encSilentOption encBits) fun p =>
        doSpendProve p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    IsOraclePPTOn (encProd encActUnlinkStepCtx (encProd encNat (encProd encBits encNat)))
      (encProd (encSilentOption (encProd encNat encActSpendRequest)) encActUnlinkSimState)
      (fun x => actUnlinkSimStep (cfg.toTyped x.1.1.1.1 x.1.1.1.2) x.1.1.2
        (ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1))
        (doCommit x.1.1.1.1 x.1.1.1.2) (doIssueProve x.1.1.1.1 x.1.1.1.2)
        (doSpendProve x.1.1.1.1 x.1.1.1.2) (.spend x.2.1 x.2.2.1 x.2.2.2) x.1.2) := by
  dsimp only [actUnlinkSimStep, WordActConfig.toTyped]
  refine isOraclePPTOn_of_optionOption (payload := encActUnlinkSimPool)
    (opt := fun x => x.1.2.pool[x.2.1]?)
    (onNone := fun x => pure (none, x.1.2))
    (onSome := fun x pt =>
      if !decide (0 < x.2.2.2 ∧ x.2.2.2 ≤ pt.bal) then pure (none, x.1.2)
      else do
        let nfSecNext ← ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1)
        let comRes ← doCommit x.1.1.1.1 x.1.1.1.2 ⟨nfSecNext, pt.tok.ctxIss, pt.bal - x.2.2.2⟩
        let nf := cfg.deriveNf x.1.1.1.1 pt.tok.nfSec
        let stmt := ⟨pt.pk, pt.tok.ctxIss, x.2.2.1, nf, x.2.2.2, comRes.2⟩
        let pf? ← doSpendProve x.1.1.1.1 x.1.1.1.2 pt.tok.cid comRes.1 stmt
            ⟨pt.tok.x, pt.tok.isInit, pt.tok.c, pt.tok.s⟩
        match pf? with
        | none => pure (none, x.1.2)
        | some pf =>
          pure (some (x.1.2.spendPending.length, ⟨nf, x.2.2.2, comRes.2, pf⟩),
            { x.1.2 with
              pool := x.1.2.pool.set x.2.1 none
              spendPending := x.1.2.spendPending ++
                [some ⟨pt.pk, ⟨comRes.1, pt.tok.ctxIss, nfSecNext, pt.bal - x.2.2.2,
                  comRes.2⟩⟩] }))
    ?_ ?_ ?_
    (fun x => by
      rcases x.1.2.pool[x.2.1]? with _ | _ | pt
      · rfl
      · rfl
      · dsimp only; split
        · rfl
        · refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun pf? => by cases pf? <;> rfl))))
  · exact ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop)
  · realize_ppt
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.bind_with
    ((cfg.nfSecretGen_ppt.preprocess (by fun_prop)).isOraclePPTOn (Operation := Unit)) ?_
  refine IsOraclePPTOn.bind_with
    (hCom.preprocess (((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (by fun_prop : ComputableInPolyTime _ _ encBits)).prod (by realize_ppt))) ?_
  refine IsOraclePPTOn.bind_with
    (hSp.preprocess (((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (by fun_prop : ComputableInPolyTime _ _ encBits)).prod
      ((by fun_prop : ComputableInPolyTime _ _ encNat).prod
        ((by fun_prop : ComputableInPolyTime _ _ encNat).prod
          ((by realize_ppt : ComputableInPolyTime _ _ encActSpendStmt).prod
            (by realize_ppt : ComputableInPolyTime _ _ encActSpendAux)))))) ?_
  refine IsOraclePPTOn.of_option_snd (by realize_ppt) ?_
  have hfst : ComputableInPolyTime
      (fun p : ((((ActUnlinkStepCtx × (ℕ × List Bool × ℕ)) × ActUnlinkSimPool wordActCarriers) ×
          List Bool) × (ℕ × List Bool)) × List Bool =>
        some (p.1.1.1.1.1.2.spendPending.length,
          ({ nf := cfg.deriveNf p.1.1.1.1.1.1.1.1 p.1.1.1.2.tok.nfSec,
             debit := p.1.1.1.1.2.2.2, cNext := p.1.2.2, proof := p.2 } :
            ActSpendRequest (List Bool) (List Bool) (List Bool))))
      (encProd (encProd (encProd (encProd (encProd encActUnlinkStepCtx
          (encProd encNat (encProd encBits encNat))) encActUnlinkSimPool)
        encBits) (encProd encNat encBits)) encBits)
      (encSilentOption (encProd encNat encActSpendRequest)) :=
    (ComputableInPolyTime.optionSome (encProd encNat encActSpendRequest)).comp (by realize_ppt)
  realize_ppt

private theorem isOraclePPTOn_actUnlinkSimStep_finalizeSpend (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))} :
    IsOraclePPTOn (encProd encActUnlinkStepCtx (encProd encNat encActSpendResponse))
      (encProd (encSilentOption encNat) encActUnlinkSimState)
      (fun x => actUnlinkSimStep (cfg.toTyped x.1.1.1.1 x.1.1.1.2) x.1.1.2
        (ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1))
        (doCommit x.1.1.1.1 x.1.1.1.2) (doIssueProve x.1.1.1.1 x.1.1.1.2)
        (doSpendProve x.1.1.1.1 x.1.1.1.2) (.finalizeSpend x.2.1 x.2.2) x.1.2) := by
  dsimp only [actUnlinkSimStep, WordActConfig.toTyped, WordSignatureScheme.toScheme]
  refine isOraclePPTOn_of_optionOption (payload := encActUnlinkSimSpend)
    (opt := fun x => x.1.2.spendPending[x.2.1]?)
    (onNone := fun x => pure (none, x.1.2))
    (onSome := fun x pps =>
      if decide (pps.pend.tNext + x.2.2.refund ≤ cfg.maxCredit x.1.1.1.1) &&
          cfg.sig.verify pps.pk
            (cfg.tag x.1.1.1.1 x.1.1.1.2 pps.pend.cNext
              ⟨false, x.2.2.refund, pps.pend.ctxIss⟩) x.2.2.sig then
        let tok' : ActSimToken wordActCarriers :=
          ⟨pps.pend.cidNext, pps.pend.ctxIss, pps.pend.nfSecNext, pps.pend.tNext,
            x.2.2.refund, false, pps.pend.cNext, x.2.2.sig⟩
        pure (some x.1.2.pool.length,
          { x.1.2 with
            spendPending := x.1.2.spendPending.set x.2.1 none
            pool := x.1.2.pool ++ [some ⟨pps.pk, pps.pend.tNext + x.2.2.refund, tok'⟩] })
      else pure (none, x.1.2))
    ?_ ?_ ?_
    (fun x => by rcases x.1.2.spendPending[x.2.1]? with _ | _ | pps <;> rfl)
  · exact ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop)
  · realize_ppt
  · realize_ppt

private theorem isOraclePPTOn_actUnlinkSimStep_pair (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))} :
    IsOraclePPTOn (encProd encActUnlinkStepCtx (encProd encNat encNat))
      (encProd (encSilentOption encNat) encActUnlinkSimState)
      (fun x => actUnlinkSimStep (cfg.toTyped x.1.1.1.1 x.1.1.1.2) x.1.1.2
        (ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1))
        (doCommit x.1.1.1.1 x.1.1.1.2) (doIssueProve x.1.1.1.1 x.1.1.1.2)
        (doSpendProve x.1.1.1.1 x.1.1.1.2) (.pair x.2.1 x.2.2) x.1.2) := by
  dsimp only [actUnlinkSimStep, WordActConfig.toTyped]
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine isOraclePPTOn_of_optionOption (payload := encActUnlinkSimPool)
    (opt := fun x : ActUnlinkStepCtx × (ℕ × ℕ) => x.1.2.pool[x.2.1]?)
    (onNone := fun x => pure (none, x.1.2))
    (onSome := fun x pt0 =>
      match x.1.2.pool[x.2.2]? with
      | some (some pt1) =>
        if !decide (pt0.pk = pt1.pk ∧ pt0.tok.ctxIss = pt1.tok.ctxIss) then pure (none, x.1.2)
        else pure (some x.1.2.pairs.length,
          { x.1.2 with
            pool := (x.1.2.pool.set x.2.1 none).set x.2.2 none
            pairs := x.1.2.pairs ++ [⟨pt0.pk, pt0.tok.ctxIss,
              ⟨.live (if x.1.1.2 then pt1.tok else pt0.tok), pt0.bal, pt1.bal⟩,
              ⟨.live (if x.1.1.2 then pt0.tok else pt1.tok), pt1.bal, pt0.bal⟩⟩] })
      | _ => pure (none, x.1.2))
    ?_ ?_ ?_
    (fun x => by
      rcases x.1.2.pool[x.2.1]? with _ | _ | pt0 <;>
        rcases x.1.2.pool[x.2.2]? with _ | _ | pt1 <;> rfl)
  · exact ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop)
  · realize_ppt
  refine isOraclePPTOn_of_optionOption (payload := encActUnlinkSimPool)
    (opt := fun x => x.1.1.2.pool[x.1.2.2]?)
    (onNone := fun x => pure (none, x.1.1.2))
    (onSome := fun x pt1 =>
      if !decide (x.2.pk = pt1.pk ∧ x.2.tok.ctxIss = pt1.tok.ctxIss) then pure (none, x.1.1.2)
      else pure (some x.1.1.2.pairs.length,
        { x.1.1.2 with
          pool := (x.1.1.2.pool.set x.1.2.1 none).set x.1.2.2 none
          pairs := x.1.1.2.pairs ++ [⟨x.2.pk, x.2.tok.ctxIss,
            ⟨.live (if x.1.1.1.2 then pt1.tok else x.2.tok), x.2.bal, pt1.bal⟩,
            ⟨.live (if x.1.1.1.2 then x.2.tok else pt1.tok), pt1.bal, x.2.bal⟩⟩] }))
    ?_ ?_ ?_
    (fun x => by rcases x.1.1.2.pool[x.1.2.2]? with _ | _ | pt1 <;> rfl)
  · exact ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop)
  · realize_ppt
  · realize_ppt

private theorem isOraclePPTOn_actUnlinkSimStep_pairSpend (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hCom : IsOraclePPTOn (encProd (encProd encUnary encBits) encActComMsg)
      (encProd encNat encBits) fun p => doCommit p.1.1 p.1.2 p.2)
    (hSp : IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux))))
      (encSilentOption encBits) fun p =>
        doSpendProve p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    IsOraclePPTOn
      (encProd encActUnlinkStepCtx (encProd encNat (encProd encPairSlot (encProd encBits encNat))))
      (encProd (encSilentOption encActSpendRequest) encActUnlinkSimState)
      (fun x => actUnlinkSimStep (cfg.toTyped x.1.1.1.1 x.1.1.1.2) x.1.1.2
        (ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1))
        (doCommit x.1.1.1.1 x.1.1.1.2) (doIssueProve x.1.1.1.1 x.1.1.1.2)
        (doSpendProve x.1.1.1.1 x.1.1.1.2)
        (.pairSpend x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) x.1.2) := by
  dsimp only [actUnlinkSimStep, WordActConfig.toTyped]
  refine isOraclePPTOn_of_option (payload := encActUnlinkSimPair)
    (opt := fun x => x.1.2.pairs[x.2.1]?)
    (onNone := fun x => pure (none, x.1.2))
    (onSome := fun x cp =>
      let ss := cp.getSlot x.2.2.1
      match ss.status with
      | .held _ => pure (none, x.1.2)
      | .live tok =>
        if !decide (0 < x.2.2.2.2 ∧ x.2.2.2.2 ≤ ss.bal0 ∧ x.2.2.2.2 ≤ ss.bal1) then
          pure (none, x.1.2)
        else do
          let nfSecNext ← ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1)
          let comRes ← doCommit x.1.1.1.1 x.1.1.1.2
            ⟨nfSecNext, cp.ctxIss, tok.t + tok.x - x.2.2.2.2⟩
          let nf := cfg.deriveNf x.1.1.1.1 tok.nfSec
          let stmt := ⟨cp.pk, cp.ctxIss, x.2.2.2.1, nf, x.2.2.2.2, comRes.2⟩
          let pf? ← doSpendProve x.1.1.1.1 x.1.1.1.2 tok.cid comRes.1 stmt
              ⟨tok.x, tok.isInit, tok.c, tok.s⟩
          match pf? with
          | none => pure (none, x.1.2)
          | some pf =>
            let ss' : ActUnlinkSimSlot wordActCarriers :=
              ⟨.held ⟨comRes.1, cp.ctxIss, nfSecNext, tok.t + tok.x - x.2.2.2.2, comRes.2⟩,
                ss.bal0 - x.2.2.2.2, ss.bal1 - x.2.2.2.2⟩
            pure (some ⟨nf, x.2.2.2.2, comRes.2, pf⟩,
              { x.1.2 with pairs := x.1.2.pairs.set x.2.1 (cp.updateSlot x.2.2.1 ss') }))
    (ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop))
    (by realize_ppt) ?_
    (fun x => by
      cases x.1.2.pairs[x.2.1]? with
      | none => rfl
      | some cp =>
        cases x.2.2.1 with
        | left =>
          dsimp only [Option.elim, ActUnlinkSimPair.getSlot, ActUnlinkSimPair.updateSlot]
          cases cp.leftSlot.status with
          | held _ => rfl
          | live _ =>
            dsimp only; split
            · rfl
            · refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                congrArg _ (funext fun pf? => by cases pf? <;> rfl)))
        | right =>
          dsimp only [Option.elim, ActUnlinkSimPair.getSlot, ActUnlinkSimPair.updateSlot]
          cases cp.rightSlot.status with
          | held _ => rfl
          | live _ =>
            dsimp only; split
            · rfl
            · refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                congrArg _ (funext fun pf? => by cases pf? <;> rfl))))
  refine isOraclePPTOn_slotStatusCases
    (st := fun x => (x.2.getSlot x.1.2.2.1).status)
    (onLive := fun x tok =>
      let ss := x.2.getSlot x.1.2.2.1
      if !decide (0 < x.1.2.2.2.2 ∧ x.1.2.2.2.2 ≤ ss.bal0 ∧ x.1.2.2.2.2 ≤ ss.bal1) then
        pure (none, x.1.1.2)
      else do
        let nfSecNext ← ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1.1)
        let comRes ← doCommit x.1.1.1.1.1 x.1.1.1.1.2
          ⟨nfSecNext, x.2.ctxIss, tok.t + tok.x - x.1.2.2.2.2⟩
        let nf := cfg.deriveNf x.1.1.1.1.1 tok.nfSec
        let stmt := ⟨x.2.pk, x.2.ctxIss, x.1.2.2.2.1, nf, x.1.2.2.2.2, comRes.2⟩
        let pf? ← doSpendProve x.1.1.1.1.1 x.1.1.1.1.2 tok.cid comRes.1 stmt
            ⟨tok.x, tok.isInit, tok.c, tok.s⟩
        match pf? with
        | none => pure (none, x.1.1.2)
        | some pf =>
          let ss' : ActUnlinkSimSlot wordActCarriers :=
            ⟨.held ⟨comRes.1, x.2.ctxIss, nfSecNext, tok.t + tok.x - x.1.2.2.2.2, comRes.2⟩,
              ss.bal0 - x.1.2.2.2.2, ss.bal1 - x.1.2.2.2.2⟩
          pure (some ⟨nf, x.1.2.2.2.2, comRes.2, pf⟩,
            { x.1.1.2 with pairs := x.1.1.2.pairs.set x.1.2.1 (x.2.updateSlot x.1.2.2.1 ss') }))
    (onHeld := fun x _ => pure (none, x.1.1.2))
    (by fun_prop) ?_ (by realize_ppt)
    (fun x => by dsimp only; cases (x.2.getSlot x.1.2.2.1).status <;> rfl)
  refine IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) ?_
  refine IsOraclePPTOn.bind_with
    ((cfg.nfSecretGen_ppt.preprocess (by fun_prop)).isOraclePPTOn (Operation := Unit)) ?_
  refine IsOraclePPTOn.bind_with
    (hCom.preprocess (((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (by fun_prop : ComputableInPolyTime _ _ encBits)).prod (by realize_ppt))) ?_
  refine IsOraclePPTOn.bind_with
    (hSp.preprocess (((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      (by fun_prop : ComputableInPolyTime _ _ encBits)).prod
      ((by fun_prop : ComputableInPolyTime _ _ encNat).prod
        ((by fun_prop : ComputableInPolyTime _ _ encNat).prod
          ((by realize_ppt : ComputableInPolyTime _ _ encActSpendStmt).prod
            (by realize_ppt : ComputableInPolyTime _ _ encActSpendAux)))))) ?_
  refine IsOraclePPTOn.of_option_snd (by realize_ppt) (by realize_ppt)

private theorem isOraclePPTOn_actUnlinkSimStep_pairFinalize (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))} :
    IsOraclePPTOn
      (encProd encActUnlinkStepCtx (encProd encNat (encProd encPairSlot encActSpendResponse)))
      (encProd encBool encActUnlinkSimState)
      (fun x => actUnlinkSimStep (cfg.toTyped x.1.1.1.1 x.1.1.1.2) x.1.1.2
        (ProbOracleComp.sample (cfg.nfSecretGen x.1.1.1.1))
        (doCommit x.1.1.1.1 x.1.1.1.2) (doIssueProve x.1.1.1.1 x.1.1.1.2)
        (doSpendProve x.1.1.1.1 x.1.1.1.2)
        (.pairFinalize x.2.1 x.2.2.1 x.2.2.2) x.1.2) := by
  dsimp only [actUnlinkSimStep, WordActConfig.toTyped, WordSignatureScheme.toScheme]
  refine isOraclePPTOn_of_option (payload := encActUnlinkSimPair)
    (opt := fun x => x.1.2.pairs[x.2.1]?)
    (onNone := fun x => pure (false, x.1.2))
    (onSome := fun x cp =>
      let ss := cp.getSlot x.2.2.1
      match ss.status with
      | .live _ => pure (false, x.1.2)
      | .held psp =>
        if decide (ss.bal0 + x.2.2.2.refund ≤ cfg.maxCredit x.1.1.1.1 ∧
            ss.bal1 + x.2.2.2.refund ≤ cfg.maxCredit x.1.1.1.1) &&
            cfg.sig.verify cp.pk
              (cfg.tag x.1.1.1.1 x.1.1.1.2 psp.cNext
                ⟨false, x.2.2.2.refund, cp.ctxIss⟩) x.2.2.2.sig then
          let tok' : ActSimToken wordActCarriers :=
            ⟨psp.cidNext, cp.ctxIss, psp.nfSecNext, psp.tNext, x.2.2.2.refund, false,
              psp.cNext, x.2.2.2.sig⟩
          let ss' : ActUnlinkSimSlot wordActCarriers :=
            ⟨.live tok', ss.bal0 + x.2.2.2.refund, ss.bal1 + x.2.2.2.refund⟩
          pure (true, { x.1.2 with pairs := x.1.2.pairs.set x.2.1 (cp.updateSlot x.2.2.1 ss') })
        else pure (false, x.1.2))
    (ComputableInPolyTime.listGetElem?_binary_with (by fun_prop) (by fun_prop))
    (by realize_ppt) ?_
    (fun x => by
      cases x.1.2.pairs[x.2.1]? with
      | none => rfl
      | some cp =>
        cases x.2.2.1 with
        | left =>
          dsimp only [Option.elim, ActUnlinkSimPair.getSlot, ActUnlinkSimPair.updateSlot]
          cases cp.leftSlot.status <;> rfl
        | right =>
          dsimp only [Option.elim, ActUnlinkSimPair.getSlot, ActUnlinkSimPair.updateSlot]
          cases cp.rightSlot.status <;> rfl)
  refine isOraclePPTOn_slotStatusCases
    (st := fun x => (x.2.getSlot x.1.2.2.1).status)
    (onLive := fun x _ => pure (false, x.1.1.2))
    (onHeld := fun x psp =>
      let ss := x.2.getSlot x.1.2.2.1
      if decide (ss.bal0 + x.1.2.2.2.refund ≤ cfg.maxCredit x.1.1.1.1.1 ∧
          ss.bal1 + x.1.2.2.2.refund ≤ cfg.maxCredit x.1.1.1.1.1) &&
          cfg.sig.verify x.2.pk
            (cfg.tag x.1.1.1.1.1 x.1.1.1.1.2 psp.cNext
              ⟨false, x.1.2.2.2.refund, x.2.ctxIss⟩) x.1.2.2.2.sig then
        let tok' : ActSimToken wordActCarriers :=
          ⟨psp.cidNext, x.2.ctxIss, psp.nfSecNext, psp.tNext, x.1.2.2.2.refund, false,
            psp.cNext, x.1.2.2.2.sig⟩
        let ss' : ActUnlinkSimSlot wordActCarriers :=
          ⟨.live tok', ss.bal0 + x.1.2.2.2.refund, ss.bal1 + x.1.2.2.2.refund⟩
        pure (true,
          { x.1.1.2 with pairs := x.1.1.2.pairs.set x.1.2.1 (x.2.updateSlot x.1.2.2.1 ss') })
      else pure (false, x.1.1.2))
    (by fun_prop) (by realize_ppt) (by realize_ppt) (fun _ => rfl)

/-- `actUnlinkSimHandlerWord` is uniform strict oracle PPT whenever its commitment and proving
callbacks are uniform strict oracle PPT in `(n, ck, ...)`. -/
theorem isOraclePPTOn_actUnlinkSimHandlerWord (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hCom : IsOraclePPTOn (encProd (encProd encUnary encBits) encActComMsg)
      (encProd encNat encBits) fun p => doCommit p.1.1 p.1.2 p.2)
    (hIss : IsOraclePPTOn
      (encProd (encProd encUnary encBits) (encProd encNat encActIssueStmt))
      (encSilentOption encBits) fun p => doIssueProve p.1.1 p.1.2 p.2.1 p.2.2)
    (hSp : IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux))))
      (encSilentOption encBits) fun p =>
        doSpendProve p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) encBool)
        encUnit encActUnlinkSimState)
      (encProd encBits encActUnlinkSimState)
      (fun ⟨caller, req, st⟩ =>
        actUnlinkSimHandlerWord cfg caller.1.1 caller.1.2 caller.2
          (doCommit caller.1.1 caller.1.2)
          (doIssueProve caller.1.1 caller.1.2)
          (doSpendProve caller.1.1 caller.1.2) req st) := by
  let P := ((ℕ × List Bool) × Bool) × (Unit × List Bool) × ActUnlinkSimState wordActCarriers
  let encCaller := encProd (encProd encUnary encBits) encBool
  let encIn := encHandlerCall encCaller encUnit encActUnlinkSimState
  dsimp only [actUnlinkSimHandlerWord]
  refine (isOraclePPTOn_actUnlinkQueryCases (encIn := encIn)
    (q := fun p : P => actUnlinkQueryDecoder.decode p.2.1.2)
    (by dsimp only [encIn, encHandlerCall]; fun_prop)
    (onIssueStart := fun p pk c₀ ctxIss =>
      (fun r => (encSilentOption (encProd encNat encActIssueRequest) r.1, r.2)) <$>
        actUnlinkSimStep (cfg.toTyped p.1.1.1 p.1.1.2) p.1.2
          (ProbOracleComp.sample (cfg.nfSecretGen p.1.1.1))
          (doCommit p.1.1.1 p.1.1.2) (doIssueProve p.1.1.1 p.1.1.2)
          (doSpendProve p.1.1.1 p.1.1.2) (.issueStart pk c₀ ctxIss) p.2.2)
    (onIssueFinish := fun p iid resp =>
      (fun r => (encSilentOption encNat r.1, r.2)) <$>
        actUnlinkSimStep (cfg.toTyped p.1.1.1 p.1.1.2) p.1.2
          (ProbOracleComp.sample (cfg.nfSecretGen p.1.1.1))
          (doCommit p.1.1.1 p.1.1.2) (doIssueProve p.1.1.1 p.1.1.2)
          (doSpendProve p.1.1.1 p.1.1.2) (.issueFinish iid resp) p.2.2)
    (onSpend := fun p tid chal debit =>
      (fun r => (encSilentOption (encProd encNat encActSpendRequest) r.1, r.2)) <$>
        actUnlinkSimStep (cfg.toTyped p.1.1.1 p.1.1.2) p.1.2
          (ProbOracleComp.sample (cfg.nfSecretGen p.1.1.1))
          (doCommit p.1.1.1 p.1.1.2) (doIssueProve p.1.1.1 p.1.1.2)
          (doSpendProve p.1.1.1 p.1.1.2) (.spend tid chal debit) p.2.2)
    (onFinalizeSpend := fun p psid resp =>
      (fun r => (encSilentOption encNat r.1, r.2)) <$>
        actUnlinkSimStep (cfg.toTyped p.1.1.1 p.1.1.2) p.1.2
          (ProbOracleComp.sample (cfg.nfSecretGen p.1.1.1))
          (doCommit p.1.1.1 p.1.1.2) (doIssueProve p.1.1.1 p.1.1.2)
          (doSpendProve p.1.1.1 p.1.1.2) (.finalizeSpend psid resp) p.2.2)
    (onPair := fun p tid0 tid1 =>
      (fun r => (encSilentOption encNat r.1, r.2)) <$>
        actUnlinkSimStep (cfg.toTyped p.1.1.1 p.1.1.2) p.1.2
          (ProbOracleComp.sample (cfg.nfSecretGen p.1.1.1))
          (doCommit p.1.1.1 p.1.1.2) (doIssueProve p.1.1.1 p.1.1.2)
          (doSpendProve p.1.1.1 p.1.1.2) (.pair tid0 tid1) p.2.2)
    (onPairSpend := fun p pid slot chal debit =>
      (fun r => (encSilentOption encActSpendRequest r.1, r.2)) <$>
        actUnlinkSimStep (cfg.toTyped p.1.1.1 p.1.1.2) p.1.2
          (ProbOracleComp.sample (cfg.nfSecretGen p.1.1.1))
          (doCommit p.1.1.1 p.1.1.2) (doIssueProve p.1.1.1 p.1.1.2)
          (doSpendProve p.1.1.1 p.1.1.2) (.pairSpend pid slot chal debit) p.2.2)
    (onPairFinalize := fun p pid slot resp =>
      (fun r => (encBool r.1, r.2)) <$>
        actUnlinkSimStep (cfg.toTyped p.1.1.1 p.1.1.2) p.1.2
          (ProbOracleComp.sample (cfg.nfSecretGen p.1.1.1))
          (doCommit p.1.1.1 p.1.1.2) (doIssueProve p.1.1.1 p.1.1.2)
          (doSpendProve p.1.1.1 p.1.1.2) (.pairFinalize pid slot resp) p.2.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_).of_eq fun p => by
      cases actUnlinkQueryDecoder.decode p.2.1.2 <;> rfl
  · refine IsOraclePPTOn.map
      (middle := encProd (encSilentOption (encProd encNat encActIssueRequest)) encActUnlinkSimState)
      (f := fun r => (encSilentOption (encProd encNat encActIssueRequest) r.1, r.2))
      ?_ (by realize_ppt)
    refine (isOraclePPTOn_actUnlinkSimStep_issueStart cfg hCom hIss
        (doSpendProve := doSpendProve)).preprocess
      (prepare := fun x : P × _ => ((x.1.1, x.1.2.2), x.2)) ?_
    dsimp only [P, encIn, encCaller, encHandlerCall]; fun_prop
  · refine IsOraclePPTOn.map
      (middle := encProd (encSilentOption encNat) encActUnlinkSimState)
      (f := fun r => (encSilentOption encNat r.1, r.2)) ?_ (by realize_ppt)
    refine (isOraclePPTOn_actUnlinkSimStep_issueFinish cfg (doCommit := doCommit)
        (doIssueProve := doIssueProve) (doSpendProve := doSpendProve)).preprocess
      (prepare := fun x : P × _ => ((x.1.1, x.1.2.2), x.2)) ?_
    dsimp only [P, encIn, encCaller, encHandlerCall]; fun_prop
  · refine IsOraclePPTOn.map
      (middle := encProd (encSilentOption (encProd encNat encActSpendRequest)) encActUnlinkSimState)
      (f := fun r => (encSilentOption (encProd encNat encActSpendRequest) r.1, r.2))
      ?_ (by realize_ppt)
    refine (isOraclePPTOn_actUnlinkSimStep_spend cfg hCom hSp
        (doIssueProve := doIssueProve)).preprocess
      (prepare := fun x : P × _ => ((x.1.1, x.1.2.2), x.2)) ?_
    dsimp only [P, encIn, encCaller, encHandlerCall]; fun_prop
  · refine IsOraclePPTOn.map
      (middle := encProd (encSilentOption encNat) encActUnlinkSimState)
      (f := fun r => (encSilentOption encNat r.1, r.2)) ?_ (by realize_ppt)
    refine (isOraclePPTOn_actUnlinkSimStep_finalizeSpend cfg (doCommit := doCommit)
        (doIssueProve := doIssueProve) (doSpendProve := doSpendProve)).preprocess
      (prepare := fun x : P × _ => ((x.1.1, x.1.2.2), x.2)) ?_
    dsimp only [P, encIn, encCaller, encHandlerCall]; fun_prop
  · refine IsOraclePPTOn.map
      (middle := encProd (encSilentOption encNat) encActUnlinkSimState)
      (f := fun r => (encSilentOption encNat r.1, r.2)) ?_ (by realize_ppt)
    refine (isOraclePPTOn_actUnlinkSimStep_pair cfg (doCommit := doCommit)
        (doIssueProve := doIssueProve) (doSpendProve := doSpendProve)).preprocess
      (prepare := fun x : P × _ => ((x.1.1, x.1.2.2), x.2)) ?_
    dsimp only [P, encIn, encCaller, encHandlerCall]; fun_prop
  · refine IsOraclePPTOn.map
      (middle := encProd (encSilentOption encActSpendRequest) encActUnlinkSimState)
      (f := fun r => (encSilentOption encActSpendRequest r.1, r.2)) ?_ (by realize_ppt)
    refine (isOraclePPTOn_actUnlinkSimStep_pairSpend cfg hCom hSp
        (doIssueProve := doIssueProve)).preprocess
      (prepare := fun x : P × _ => ((x.1.1, x.1.2.2), x.2)) ?_
    dsimp only [P, encIn, encCaller, encHandlerCall]; fun_prop
  · refine IsOraclePPTOn.map
      (middle := encProd encBool encActUnlinkSimState)
      (f := fun r => (encBool r.1, r.2)) ?_ (by realize_ppt)
    refine (isOraclePPTOn_actUnlinkSimStep_pairFinalize cfg (doCommit := doCommit)
        (doIssueProve := doIssueProve) (doSpendProve := doSpendProve)).preprocess
      (prepare := fun x : P × _ => ((x.1.1, x.1.2.2), x.2)) ?_
    dsimp only [P, encIn, encCaller, encHandlerCall]; fun_prop

end Handler

/-! ### 3. Shared state invariant, additive state growth, and unified runner -/

section StateGrowth

/-- Uniform field-length bounds on a pending issuance entry. -/
private structure ActUnlinkIssWithin (maxCred nfCap reqCap comCap : ℕ)
    (pi : ActUnlinkSimIss wordActCarriers) : Prop where
  cid_le : (encNat pi.cid).length ≤ comCap
  pk_le : pi.pk.length ≤ reqCap
  cred_le : pi.initialCredits ≤ maxCred
  ctx_le : pi.ctxIss.length ≤ reqCap
  nf_le : pi.nfSec.length ≤ nfCap
  c_le : pi.c.length ≤ comCap

/-- Uniform field-length and balance bounds on a simulated token. -/
private structure ActUnlinkTokWithin (maxCred nfCap reqCap comCap bal : ℕ)
    (tok : ActSimToken wordActCarriers) : Prop where
  cid_le : (encNat tok.cid).length ≤ comCap
  ctx_le : tok.ctxIss.length ≤ reqCap
  nf_le : tok.nfSec.length ≤ nfCap
  bal_eq : tok.t + tok.x = bal
  bal_le : bal ≤ maxCred
  c_le : tok.c.length ≤ comCap
  s_le : tok.s.length ≤ reqCap

/-- Uniform field-length bounds on a simulated pending spend. -/
private structure ActUnlinkPendWithin (maxCred nfCap reqCap comCap : ℕ)
    (pend : ActSimPending wordActCarriers) : Prop where
  cid_le : (encNat pend.cidNext).length ≤ comCap
  ctx_le : pend.ctxIss.length ≤ reqCap
  nf_le : pend.nfSecNext.length ≤ nfCap
  tNext_le : pend.tNext ≤ maxCred
  cNext_le : pend.cNext.length ≤ comCap

/-- Uniform field-length and balance bounds on a challenge-pair slot. -/
private structure ActUnlinkSlotWithin (maxCred nfCap reqCap comCap : ℕ) (b : Bool)
    (ss : ActUnlinkSimSlot wordActCarriers) : Prop where
  bal0_le : ss.bal0 ≤ maxCred
  bal1_le : ss.bal1 ≤ maxCred
  status_ok : match ss.status with
    | .live tok => ActUnlinkTokWithin maxCred nfCap reqCap comCap
        (if b then ss.bal1 else ss.bal0) tok
    | .held pend => pend.tNext = (if b then ss.bal1 else ss.bal0) ∧
        ActUnlinkPendWithin maxCred nfCap reqCap comCap pend

/-- Uniform field-length and balance invariant on `ActUnlinkSimState wordActCarriers`,
ensuring every entry inserted or updated during `actUnlinkSimHandlerWord` has encoded size
bounded linearly in `reqCap + nfCap + (encNat maxCred).length + comCap`. -/
private structure ActUnlinkStateWithin (maxCred nfCap reqCap comCap : ℕ) (b : Bool)
    (st : ActUnlinkSimState wordActCarriers) : Prop where
  /-- Pending issuances satisfy field bounds. -/
  iss_ok : ∀ pi, some pi ∈ st.issPending → ActUnlinkIssWithin maxCred nfCap reqCap comCap pi
  /-- Live pool entries satisfy field and balance bounds. -/
  pool_ok : ∀ pt, some pt ∈ st.pool →
    pt.pk.length ≤ reqCap ∧ ActUnlinkTokWithin maxCred nfCap reqCap comCap pt.bal pt.tok
  /-- Pending pool spends satisfy field bounds. -/
  spend_ok : ∀ pps, some pps ∈ st.spendPending →
    pps.pk.length ≤ reqCap ∧ ActUnlinkPendWithin maxCred nfCap reqCap comCap pps.pend
  /-- Challenge pairs satisfy field and slot bounds. -/
  pairs_ok : ∀ cp ∈ st.pairs,
    cp.pk.length ≤ reqCap ∧ cp.ctxIss.length ≤ reqCap ∧
    ActUnlinkSlotWithin maxCred nfCap reqCap comCap b cp.leftSlot ∧
    ActUnlinkSlotWithin maxCred nfCap reqCap comCap b cp.rightSlot

private theorem ActUnlinkIssWithin.enc_le {maxCred nfCap reqCap comCap : ℕ}
    {pi : ActUnlinkSimIss wordActCarriers}
    (h : ActUnlinkIssWithin maxCred nfCap reqCap comCap pi) :
    (encActUnlinkSimIss pi).length ≤
      3 * comCap + 4 * reqCap + 2 * (encNat maxCred).length + 2 * nfCap + 6 := by
  have hcid := h.cid_le
  have hpk := h.pk_le
  have hcred := length_encNat_mono h.cred_le
  have hctx := h.ctx_le
  have hnf := h.nf_le
  have hc := h.c_le
  enc_len [encActUnlinkSimIss_apply]

private theorem ActUnlinkTokWithin.enc_le {maxCred nfCap reqCap comCap bal : ℕ}
    {tok : ActSimToken wordActCarriers}
    (h : ActUnlinkTokWithin maxCred nfCap reqCap comCap bal tok) :
    (encActSimToken tok).length ≤
      4 * comCap + 3 * reqCap + 2 * nfCap + 4 * (encNat maxCred).length + 12 := by
  have hcid := h.cid_le
  have hctx := h.ctx_le
  have hnf := h.nf_le
  have ht : (encNat tok.t).length ≤ (encNat maxCred).length :=
    length_encNat_mono (by have := h.bal_eq; have := h.bal_le; omega)
  have hx : (encNat tok.x).length ≤ (encNat maxCred).length :=
    length_encNat_mono (by have := h.bal_eq; have := h.bal_le; omega)
  have hc := h.c_le
  have hs := h.s_le
  enc_len [encActSimToken_apply]

private theorem ActUnlinkPendWithin.enc_le {maxCred nfCap reqCap comCap : ℕ}
    {pend : ActSimPending wordActCarriers}
    (h : ActUnlinkPendWithin maxCred nfCap reqCap comCap pend) :
    (encActSimPending pend).length ≤
      3 * comCap + 2 * reqCap + 2 * nfCap + 2 * (encNat maxCred).length + 6 := by
  have hcid := h.cid_le
  have hctx := h.ctx_le
  have hnf := h.nf_le
  have ht := length_encNat_mono h.tNext_le
  have hc := h.cNext_le
  enc_len [encActSimPending_apply]

private theorem ActUnlinkSlotWithin.enc_le {maxCred nfCap reqCap comCap : ℕ} {b : Bool}
    {ss : ActUnlinkSimSlot wordActCarriers}
    (h : ActUnlinkSlotWithin maxCred nfCap reqCap comCap b ss) :
    (encActUnlinkSimSlot ss).length ≤
      8 * comCap + 6 * reqCap + 4 * nfCap + 11 * (encNat maxCred).length + 30 := by
  have hb0 := length_encNat_mono h.bal0_le
  have hb1 := length_encNat_mono h.bal1_le
  have hst : (encActUnlinkSimSlotStatus ss.status).length ≤
      4 * comCap + 3 * reqCap + 2 * nfCap + 4 * (encNat maxCred).length + 13 := by
    have hok := h.status_ok
    cases hss : ss.status with
    | live tok =>
      rw [hss] at hok
      have htk := hok.enc_le
      change (encSum encActSimToken encActSimPending (.inl tok)).length ≤ _
      enc_len
    | held pend =>
      rw [hss] at hok
      have hp := hok.2.enc_le
      change (encSum encActSimToken encActSimPending (.inr pend)).length ≤ _
      enc_len
  enc_len [encActUnlinkSimSlot_apply]

private theorem length_encList_set_none_le {α : Type} (enc : α ↪ List Bool)
    (xs : List (Option α)) (i : ℕ) :
    (encList (encSilentOption enc) (xs.set i none)).length ≤
      (encList (encSilentOption enc) xs).length := by
  cases h : xs[i]? with
  | none =>
    have hge : xs.length ≤ i := List.getElem?_eq_none_iff.mp h
    rw [List.set_eq_of_length_le hge]
  | some e =>
    have hset := length_encList_set_eq (encSilentOption enc) xs i e none h
    have h0 : (encSilentOption enc none).length = 0 := by simp [encSilentOption_none]
    omega

private theorem mem_list_set_pair {α : Type} {xs : List α} {i : ℕ} {v x : α}
    (hx : x ∈ xs.set i v) : x ∈ xs ∨ x = v := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a h)
    | succ j =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih h with h' | rfl
        · exact Or.inl (List.mem_cons_of_mem a h')
        · exact Or.inr rfl

private theorem mem_list_set_none {α : Type} {xs : List (Option α)} {i : ℕ} {x : α}
    (hx : some x ∈ xs.set i none) : some x ∈ xs := by
  rcases mem_list_set_pair hx with h | h
  · exact h
  · exact nomatch h

/-- Additive state-growth step allowance for `actUnlinkSimHandlerWord`. -/
private def actUnlinkStateGrowth (maxCred nfCap reqCap comCap : ℕ) : ℕ :=
  64 * comCap + 64 * reqCap + 32 * nfCap + 80 * (encNat maxCred).length + 256

/-- Every supported transition of `actUnlinkSimHandlerWord` preserves `ActUnlinkStateWithin` and
grows `(encActUnlinkSimState st).length` by at most `actUnlinkStateGrowth`. -/
private theorem actUnlinkSimHandlerWord_preserves_and_growth (cfg : WordActConfig)
    {n maxCred nfCap reqCap comCap : ℕ} {ck : List Bool} {b : Bool}
    {doCommit : ActComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hMax : cfg.maxCredit n ≤ maxCred)
    (hNf : ∀ nf ∈ (ProbComp.eval (cfg.nfSecretGen n)).support, nf.length ≤ nfCap)
    (hCom : ∀ m : ActComMsg (List Bool) (List Bool),
      m.nfSec.length ≤ nfCap → m.ctxIss.length ≤ reqCap → m.credit ≤ maxCred →
      ∀ r ∈ OracleComp.support (doCommit m), (encNat r.1).length ≤ comCap ∧ r.2.length ≤ comCap)
    (req : Unit × List Bool) (st : ActUnlinkSimState wordActCarriers)
    (hReq : (encActUnlinkQuery (actUnlinkQueryDecoder.decode req.2)).length ≤ reqCap)
    (hInv : ActUnlinkStateWithin maxCred nfCap reqCap comCap b st)
    (res : List Bool × ActUnlinkSimState wordActCarriers)
    (hRes : res ∈ OracleComp.support (actUnlinkSimHandlerWord cfg n ck b
      doCommit doIssueProve doSpendProve req st)) :
    ActUnlinkStateWithin maxCred nfCap reqCap comCap b res.2 ∧
    (encActUnlinkSimState res.2).length ≤
      (encActUnlinkSimState st).length + actUnlinkStateGrowth maxCred nfCap reqCap comCap := by
  dsimp only [actUnlinkSimHandlerWord] at hRes
  obtain ⟨⟨rep, st'⟩, hStep, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hRes
  cases hEq
  dsimp only
  generalize actUnlinkQueryDecoder.decode req.2 = q at rep hStep hReq
  cases q with
  | issueStart pk c₀ ctxIss =>
    change (encActUnlinkQuerySum (.inl (pk, c₀, ctxIss))).length ≤ reqCap at hReq
    have hpk : pk.length ≤ reqCap := by enc_len [encActUnlinkQuerySum] at hReq ⊢
    have hctx : ctxIss.length ≤ reqCap := by enc_len [encActUnlinkQuerySum] at hReq ⊢
    dsimp only [actUnlinkSimStep, WordActConfig.toTyped] at hStep
    by_cases hc : 0 < c₀ ∧ c₀ ≤ cfg.maxCredit n
    · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      supp_cases hStep [OracleComp.support] with ⟨nfSec, hnf, comRes, hcom, pf?, _, hEnd⟩
      have hnfL : nfSec.length ≤ nfCap := hNf nfSec (by simpa using hnf)
      have htInit : (if cfg.proofFreeIssue then 0 else c₀) ≤ maxCred := by
        cases cfg.proofFreeIssue <;> simp; omega
      obtain ⟨hcidL, hcL⟩ := hCom ⟨nfSec, ctxIss, if cfg.proofFreeIssue then 0 else c₀⟩
        hnfL hctx htInit comRes hcom
      cases pf? with
      | none =>
        supp_cases hEnd [OracleComp.support]
        exact ⟨hInv, Nat.le_add_right _ _⟩
      | some pf =>
        supp_cases hEnd [OracleComp.support]
        have hNew : ActUnlinkIssWithin maxCred nfCap reqCap comCap
            ⟨comRes.1, pk, c₀, ctxIss, nfSec, comRes.2⟩ :=
          ⟨hcidL, hpk, hc.2.trans hMax, hctx, hnfL, hcL⟩
        refine ⟨⟨fun pi hpi => ?_, hInv.pool_ok, hInv.spend_ok, hInv.pairs_ok⟩, ?_⟩
        · rcases List.mem_append.mp hpi with h | h
          · exact hInv.iss_ok pi h
          · simp only [List.mem_singleton, Option.some.injEq] at h; subst h; exact hNew
        · have he := hNew.enc_le
          have happ := AnonymousToken.length_encList_append_singleton
            (encSilentOption encActUnlinkSimIss) st.issPending
            (some ⟨comRes.1, pk, c₀, ctxIss, nfSec, comRes.2⟩)
          have hopt : (encSilentOption encActUnlinkSimIss
              (some ⟨comRes.1, pk, c₀, ctxIss, nfSec, comRes.2⟩)).length =
              (encActUnlinkSimIss ⟨comRes.1, pk, c₀, ctxIss, nfSec, comRes.2⟩).length + 1 := by
            simp [encSilentOption_some]
          enc_len [encActUnlinkSimState_apply, actUnlinkStateGrowth]
    · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte] at hStep
      supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
  | issueFinish iid resp =>
    change (encActUnlinkQuerySum (.inr (.inl (iid, resp)))).length ≤ reqCap at hReq
    have hsig : resp.sig.length ≤ reqCap := by
      enc_len [encActUnlinkQuerySum, encActIssueResponse_apply] at hReq ⊢
    dsimp only [actUnlinkSimStep, WordActConfig.toTyped] at hStep
    rcases hget : st.issPending[iid]? with _ | _ | pi
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget] at hStep
      have hpi := hInv.iss_ok pi (List.mem_of_getElem? hget)
      have hsetLe := length_encList_set_none_le encActUnlinkSimIss st.issPending iid
      by_cases hok : (decide (resp.amount = pi.initialCredits) &&
          (cfg.sig.toScheme n).verify pi.pk
            (cfg.tag n ck pi.c (actIssueAttr cfg.proofFreeIssue pi.initialCredits pi.ctxIss))
            resp.sig) = true
      · simp only [hok, ↓reduceIte] at hStep
        supp_cases hStep [OracleComp.support]
        have hTok : ActUnlinkTokWithin maxCred nfCap reqCap comCap pi.initialCredits
            ⟨pi.cid, pi.ctxIss, pi.nfSec, if cfg.proofFreeIssue then 0 else pi.initialCredits,
              if cfg.proofFreeIssue then pi.initialCredits else 0, cfg.proofFreeIssue, pi.c,
              resp.sig⟩ :=
          ⟨hpi.cid_le, hpi.ctx_le, hpi.nf_le, by cases cfg.proofFreeIssue <;> simp,
            hpi.cred_le, hpi.c_le, hsig⟩
        refine ⟨⟨fun p hp => hInv.iss_ok p (mem_list_set_none hp), fun pt hpt => ?_,
            hInv.spend_ok, hInv.pairs_ok⟩, ?_⟩
        · rcases List.mem_append.mp hpt with h | h
          · exact hInv.pool_ok pt h
          · simp only [List.mem_singleton, Option.some.injEq] at h; subst h; exact ⟨hpi.pk_le, hTok⟩
        · have htk := hTok.enc_le
          have hpk := hpi.pk_le
          have hcred := length_encNat_mono hpi.cred_le
          let newPool : ActUnlinkSimPool wordActCarriers :=
            ⟨pi.pk, pi.initialCredits, ⟨pi.cid, pi.ctxIss, pi.nfSec,
              if cfg.proofFreeIssue then 0 else pi.initialCredits,
              if cfg.proofFreeIssue then pi.initialCredits else 0, cfg.proofFreeIssue, pi.c,
              resp.sig⟩⟩
          have hpoolEnc : (encActUnlinkSimPool newPool).length ≤
              4 * comCap + 5 * reqCap + 2 * nfCap + 6 * (encNat maxCred).length + 16 := by
            enc_len [newPool, encActUnlinkSimPool_apply]
          have happ := AnonymousToken.length_encList_append_singleton
            (encSilentOption encActUnlinkSimPool) st.pool (some newPool)
          have hopt : (encSilentOption encActUnlinkSimPool (some newPool)).length =
              (encActUnlinkSimPool newPool).length + 1 := by simp [encSilentOption_some]
          let stNext : ActUnlinkSimState wordActCarriers :=
            { st with
              issPending := st.issPending.set iid none
              pool := st.pool ++ [some newPool] }
          change (encActUnlinkSimState stNext).length ≤ _
          enc_len [stNext, encActUnlinkSimState_apply, actUnlinkStateGrowth]
      · simp only [hok] at hStep
        supp_cases hStep [OracleComp.support]
        refine ⟨⟨fun p hp => hInv.iss_ok p (mem_list_set_none hp), hInv.pool_ok, hInv.spend_ok,
            hInv.pairs_ok⟩, ?_⟩
        enc_len [encActUnlinkSimState_apply, actUnlinkStateGrowth]
  | spend tid chal debit =>
    dsimp only [actUnlinkSimStep, WordActConfig.toTyped] at hStep
    rcases hget : st.pool[tid]? with _ | _ | pt
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget] at hStep
      obtain ⟨hpk, htok⟩ := hInv.pool_ok pt (List.mem_of_getElem? hget)
      by_cases hc : 0 < debit ∧ debit ≤ pt.bal
      · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
        supp_cases hStep [OracleComp.support] with ⟨nfSecNext, hnf, comRes, hcom, pf?, _, hEnd⟩
        have hnfL : nfSecNext.length ≤ nfCap := hNf nfSecNext (by simpa using hnf)
        have htNext : pt.bal - debit ≤ maxCred := Nat.le_trans (Nat.sub_le _ _) htok.bal_le
        obtain ⟨hcidL, hcL⟩ := hCom ⟨nfSecNext, pt.tok.ctxIss, pt.bal - debit⟩
          hnfL htok.ctx_le htNext comRes hcom
        cases pf? with
        | none =>
          supp_cases hEnd [OracleComp.support]
          exact ⟨hInv, Nat.le_add_right _ _⟩
        | some pf =>
          supp_cases hEnd [OracleComp.support]
          have hPend : ActUnlinkPendWithin maxCred nfCap reqCap comCap
              ⟨comRes.1, pt.tok.ctxIss, nfSecNext, pt.bal - debit, comRes.2⟩ :=
            ⟨hcidL, htok.ctx_le, hnfL, htNext, hcL⟩
          have hsetLe := length_encList_set_none_le encActUnlinkSimPool st.pool tid
          refine ⟨⟨hInv.iss_ok, fun p hp => hInv.pool_ok p (mem_list_set_none hp),
              fun pps hpps => ?_, hInv.pairs_ok⟩, ?_⟩
          · rcases List.mem_append.mp hpps with h | h
            · exact hInv.spend_ok pps h
            · simp only [List.mem_singleton, Option.some.injEq] at h; subst h
              exact ⟨hpk, hPend⟩
          · have hpL := hPend.enc_le
            let newSpend : ActUnlinkSimSpend wordActCarriers :=
              ⟨pt.pk, ⟨comRes.1, pt.tok.ctxIss, nfSecNext, pt.bal - debit, comRes.2⟩⟩
            have hspEnc : (encActUnlinkSimSpend newSpend).length ≤
                4 * comCap + 4 * reqCap + 2 * nfCap + 2 * (encNat maxCred).length + 10 := by
              enc_len [newSpend, encActUnlinkSimSpend_apply]
            have happ := AnonymousToken.length_encList_append_singleton
              (encSilentOption encActUnlinkSimSpend) st.spendPending (some newSpend)
            have hopt : (encSilentOption encActUnlinkSimSpend (some newSpend)).length =
                (encActUnlinkSimSpend newSpend).length + 1 := by simp [encSilentOption_some]
            let stNext : ActUnlinkSimState wordActCarriers :=
              { st with
                pool := st.pool.set tid none
                spendPending := st.spendPending ++ [some newSpend] }
            change (encActUnlinkSimState stNext).length ≤ _
            enc_len [stNext, encActUnlinkSimState_apply, actUnlinkStateGrowth]
      · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte] at hStep
        supp_cases hStep [OracleComp.support]
        exact ⟨hInv, Nat.le_add_right _ _⟩
  | finalizeSpend psid resp =>
    change (encActUnlinkQuerySum (.inr (.inr (.inr (.inl (psid, resp)))))).length ≤ reqCap at hReq
    have hsig : resp.sig.length ≤ reqCap := by
      enc_len [encActUnlinkQuerySum, encActSpendResponse_apply] at hReq ⊢
    dsimp only [actUnlinkSimStep, WordActConfig.toTyped] at hStep
    rcases hget : st.spendPending[psid]? with _ | _ | pps
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget] at hStep
      obtain ⟨hpk, hpend⟩ := hInv.spend_ok pps (List.mem_of_getElem? hget)
      by_cases hc : (decide (pps.pend.tNext + resp.refund ≤ cfg.maxCredit n) &&
          (cfg.sig.toScheme n).verify pps.pk
            (cfg.tag n ck pps.pend.cNext ⟨false, resp.refund, pps.pend.ctxIss⟩) resp.sig) = true
      · simp only [hc, ↓reduceIte] at hStep
        supp_cases hStep [OracleComp.support]
        have hbalLe : pps.pend.tNext + resp.refund ≤ maxCred :=
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1).trans hMax
        have hTok : ActUnlinkTokWithin maxCred nfCap reqCap comCap
            (pps.pend.tNext + resp.refund)
            ⟨pps.pend.cidNext, pps.pend.ctxIss, pps.pend.nfSecNext, pps.pend.tNext,
              resp.refund, false, pps.pend.cNext, resp.sig⟩ :=
          ⟨hpend.cid_le, hpend.ctx_le, hpend.nf_le, rfl, hbalLe, hpend.cNext_le, hsig⟩
        have hsetLe := length_encList_set_none_le encActUnlinkSimSpend st.spendPending psid
        refine ⟨⟨hInv.iss_ok, fun pt hpt => ?_,
            fun p hp => hInv.spend_ok p (mem_list_set_none hp), hInv.pairs_ok⟩, ?_⟩
        · rcases List.mem_append.mp hpt with h | h
          · exact hInv.pool_ok pt h
          · simp only [List.mem_singleton, Option.some.injEq] at h; subst h; exact ⟨hpk, hTok⟩
        · have htk := hTok.enc_le
          have hbalEnc := length_encNat_mono hbalLe
          let newPool : ActUnlinkSimPool wordActCarriers :=
            ⟨pps.pk, pps.pend.tNext + resp.refund,
              ⟨pps.pend.cidNext, pps.pend.ctxIss, pps.pend.nfSecNext, pps.pend.tNext,
                resp.refund, false, pps.pend.cNext, resp.sig⟩⟩
          have hpoolEnc : (encActUnlinkSimPool newPool).length ≤
              4 * comCap + 5 * reqCap + 2 * nfCap + 6 * (encNat maxCred).length + 16 := by
            enc_len [newPool, encActUnlinkSimPool_apply]
          have happ := AnonymousToken.length_encList_append_singleton
            (encSilentOption encActUnlinkSimPool) st.pool (some newPool)
          have hopt : (encSilentOption encActUnlinkSimPool (some newPool)).length =
              (encActUnlinkSimPool newPool).length + 1 := by simp [encSilentOption_some]
          let stNext : ActUnlinkSimState wordActCarriers :=
            { st with
              pool := st.pool ++ [some newPool]
              spendPending := st.spendPending.set psid none }
          change (encActUnlinkSimState stNext).length ≤ _
          enc_len [stNext, encActUnlinkSimState_apply, actUnlinkStateGrowth]
      · simp only [hc] at hStep
        supp_cases hStep [OracleComp.support]
        exact ⟨hInv, Nat.le_add_right _ _⟩
  | pair tid0 tid1 =>
    dsimp only [actUnlinkSimStep, WordActConfig.toTyped] at hStep
    by_cases hne : tid0 = tid1
    · simp only [decide_eq_true hne, ↓reduceIte] at hStep
      supp_cases hStep [OracleComp.support]; exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hStep
      rcases hget0 : st.pool[tid0]? with _ | _ | pt0 <;>
        rcases hget1 : st.pool[tid1]? with _ | _ | pt1 <;>
        simp only [hget0, hget1] at hStep
      case some.some.some.some =>
        obtain ⟨hpk0, htok0⟩ := hInv.pool_ok pt0 (List.mem_of_getElem? hget0)
        obtain ⟨_, htok1⟩ := hInv.pool_ok pt1 (List.mem_of_getElem? hget1)
        by_cases hmatch : pt0.pk = pt1.pk ∧ pt0.tok.ctxIss = pt1.tok.ctxIss
        · simp only [decide_eq_true hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          supp_cases hStep [OracleComp.support]
          have hLSlot : ActUnlinkSlotWithin maxCred nfCap reqCap comCap b
              ⟨.live (if b then pt1.tok else pt0.tok), pt0.bal, pt1.bal⟩ :=
            ⟨htok0.bal_le, htok1.bal_le, by cases b <;> simpa using ‹_›⟩
          have hRSlot : ActUnlinkSlotWithin maxCred nfCap reqCap comCap b
              ⟨.live (if b then pt0.tok else pt1.tok), pt1.bal, pt0.bal⟩ :=
            ⟨htok1.bal_le, htok0.bal_le, by cases b <;> simpa using ‹_›⟩
          have hset0 := length_encList_set_none_le encActUnlinkSimPool st.pool tid0
          have hset1 := length_encList_set_none_le encActUnlinkSimPool (st.pool.set tid0 none) tid1
          refine ⟨⟨hInv.iss_ok,
              fun p hp => hInv.pool_ok p (mem_list_set_none (mem_list_set_none hp)),
              hInv.spend_ok, fun cp hcp => ?_⟩, ?_⟩
          · rcases List.mem_append.mp hcp with h | h
            · exact hInv.pairs_ok cp h
            · simp only [List.mem_singleton] at h; subst h
              exact ⟨hpk0, htok0.ctx_le, hLSlot, hRSlot⟩
          · have hL := hLSlot.enc_le
            have hR := hRSlot.enc_le
            have hctx0 := htok0.ctx_le
            let newPair : ActUnlinkSimPair wordActCarriers :=
              ⟨pt0.pk, pt0.tok.ctxIss,
                ⟨.live (if b then pt1.tok else pt0.tok), pt0.bal, pt1.bal⟩,
                ⟨.live (if b then pt0.tok else pt1.tok), pt1.bal, pt0.bal⟩⟩
            have hpairEnc : (encActUnlinkSimPair newPair).length ≤
                24 * comCap + 22 * reqCap + 12 * nfCap + 33 * (encNat maxCred).length + 96 := by
              enc_len [newPair, encActUnlinkSimPair_apply]
            have happ := AnonymousToken.length_encList_append_singleton
              encActUnlinkSimPair st.pairs newPair
            let stNext : ActUnlinkSimState wordActCarriers :=
              { st with
                pool := (st.pool.set tid0 none).set tid1 none
                pairs := st.pairs ++ [newPair] }
            change (encActUnlinkSimState stNext).length ≤ _
            enc_len [stNext, encActUnlinkSimState_apply, actUnlinkStateGrowth]
        · simp only [decide_eq_false hmatch, Bool.not_false, ↓reduceIte] at hStep
          supp_cases hStep [OracleComp.support]; exact ⟨hInv, Nat.le_add_right _ _⟩
      all_goals (supp_cases hStep [OracleComp.support]; exact ⟨hInv, Nat.le_add_right _ _⟩)
  | pairSpend pid slot chal debit =>
    dsimp only [actUnlinkSimStep, WordActConfig.toTyped] at hStep
    rcases hget : st.pairs[pid]? with _ | cp
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget, ActUnlinkSimPair.match_slot] at hStep
      obtain ⟨hpk, hctx, hLInv, hRInv⟩ := hInv.pairs_ok cp (List.mem_of_getElem? hget)
      have hssInv : ActUnlinkSlotWithin maxCred nfCap reqCap comCap b (cp.getSlot slot) := by
        cases slot <;> assumption
      rcases hstat : (cp.getSlot slot).status with tok | pend
      · simp only [hstat] at hStep
        have htok := hssInv.status_ok
        rw [hstat] at htok
        by_cases hc : 0 < debit ∧ debit ≤ (cp.getSlot slot).bal0 ∧ debit ≤ (cp.getSlot slot).bal1
        · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
          supp_cases hStep [OracleComp.support] with ⟨nfSecNext, hnf, comRes, hcom, pf?, _, hEnd⟩
          have hnfL : nfSecNext.length ≤ nfCap := hNf nfSecNext (by simpa using hnf)
          have htNextEq : tok.t + tok.x - debit =
              if b then (cp.getSlot slot).bal1 - debit else (cp.getSlot slot).bal0 - debit := by
            rw [htok.bal_eq]; cases b <;> rfl
          have htNextLe : tok.t + tok.x - debit ≤ maxCred :=
            Nat.le_trans (Nat.sub_le _ _) (by rw [htok.bal_eq]; exact htok.bal_le)
          obtain ⟨hcidL, hcL⟩ := hCom ⟨nfSecNext, cp.ctxIss, tok.t + tok.x - debit⟩
            hnfL hctx htNextLe comRes hcom
          cases pf? with
          | none =>
            supp_cases hEnd [OracleComp.support]; exact ⟨hInv, Nat.le_add_right _ _⟩
          | some pf =>
            supp_cases hEnd [OracleComp.support]
            let ss' : ActUnlinkSimSlot wordActCarriers :=
              ⟨.held ⟨comRes.1, cp.ctxIss, nfSecNext, tok.t + tok.x - debit, comRes.2⟩,
                (cp.getSlot slot).bal0 - debit, (cp.getSlot slot).bal1 - debit⟩
            have hss' : ActUnlinkSlotWithin maxCred nfCap reqCap comCap b ss' :=
              ⟨Nat.le_trans (Nat.sub_le _ _) hssInv.bal0_le,
               Nat.le_trans (Nat.sub_le _ _) hssInv.bal1_le,
               htNextEq, hcidL, hctx, hnfL, htNextLe, hcL⟩
            let cp' := match slot with
              | .left => { cp with leftSlot := ss' }
              | .right => { cp with rightSlot := ss' }
            have hcp' : cp'.pk.length ≤ reqCap ∧ cp'.ctxIss.length ≤ reqCap ∧
                ActUnlinkSlotWithin maxCred nfCap reqCap comCap b cp'.leftSlot ∧
                ActUnlinkSlotWithin maxCred nfCap reqCap comCap b cp'.rightSlot := by
              cases slot
              · exact ⟨hpk, hctx, hss', hRInv⟩
              · exact ⟨hpk, hctx, hLInv, hss'⟩
            have hset := length_encList_set_eq encActUnlinkSimPair st.pairs pid cp cp' hget
            have hL := hcp'.2.2.1.enc_le
            have hR := hcp'.2.2.2.enc_le
            have hpk' := hcp'.1
            have hctx' := hcp'.2.1
            have hcpEnc : (encActUnlinkSimPair cp').length ≤
                24 * comCap + 22 * reqCap + 12 * nfCap + 33 * (encNat maxCred).length + 96 := by
              enc_len [encActUnlinkSimPair_apply]
            refine ⟨⟨hInv.iss_ok, hInv.pool_ok, hInv.spend_ok, fun p hp => ?_⟩, ?_⟩
            · rcases mem_list_set_pair hp with h | rfl
              · exact hInv.pairs_ok p h
              · exact hcp'
            · change (encActUnlinkSimState { st with pairs := st.pairs.set pid cp' }).length ≤ _
              enc_len [encActUnlinkSimState_apply, actUnlinkStateGrowth]
        · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte] at hStep
          supp_cases hStep [OracleComp.support]; exact ⟨hInv, Nat.le_add_right _ _⟩
      · simp only [hstat] at hStep; supp_cases hStep [OracleComp.support]
        exact ⟨hInv, Nat.le_add_right _ _⟩
  | pairFinalize pid slot resp =>
    change (encActUnlinkQuerySum
      (.inr (.inr (.inr (.inr (.inr (.inr (pid, slot, resp)))))))).length ≤ reqCap at hReq
    have hsig : resp.sig.length ≤ reqCap := by
      enc_len [encActUnlinkQuerySum, encActSpendResponse_apply] at hReq ⊢
    dsimp only [actUnlinkSimStep, WordActConfig.toTyped] at hStep
    rcases hget : st.pairs[pid]? with _ | cp
    · simp only [hget] at hStep; supp_cases hStep [OracleComp.support]
      exact ⟨hInv, Nat.le_add_right _ _⟩
    · simp only [hget, ActUnlinkSimPair.match_slot] at hStep
      obtain ⟨hpk, hctx, hLInv, hRInv⟩ := hInv.pairs_ok cp (List.mem_of_getElem? hget)
      have hssInv : ActUnlinkSlotWithin maxCred nfCap reqCap comCap b (cp.getSlot slot) := by
        cases slot <;> assumption
      rcases hstat : (cp.getSlot slot).status with tok | psp
      · simp only [hstat] at hStep; supp_cases hStep [OracleComp.support]
        exact ⟨hInv, Nat.le_add_right _ _⟩
      · simp only [hstat] at hStep
        have hok := hssInv.status_ok
        rw [hstat] at hok
        obtain ⟨htEq, hpend⟩ := hok
        by_cases hc : (decide ((cp.getSlot slot).bal0 + resp.refund ≤ cfg.maxCredit n ∧
            (cp.getSlot slot).bal1 + resp.refund ≤ cfg.maxCredit n) &&
            (cfg.sig.toScheme n).verify cp.pk
              (cfg.tag n ck psp.cNext ⟨false, resp.refund, cp.ctxIss⟩) resp.sig) = true
        · simp only [hc, ↓reduceIte] at hStep
          supp_cases hStep [OracleComp.support]
          have hcaps := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1
          have hb0Le : (cp.getSlot slot).bal0 + resp.refund ≤ maxCred := hcaps.1.trans hMax
          have hb1Le : (cp.getSlot slot).bal1 + resp.refund ≤ maxCred := hcaps.2.trans hMax
          let tok' : ActSimToken wordActCarriers :=
            ⟨psp.cidNext, cp.ctxIss, psp.nfSecNext, psp.tNext, resp.refund, false,
              psp.cNext, resp.sig⟩
          let ss' : ActUnlinkSimSlot wordActCarriers :=
            ⟨.live tok', (cp.getSlot slot).bal0 + resp.refund,
              (cp.getSlot slot).bal1 + resp.refund⟩
          have hss' : ActUnlinkSlotWithin maxCred nfCap reqCap comCap b ss' :=
            ⟨hb0Le, hb1Le, hpend.cid_le, hctx, hpend.nf_le,
              by dsimp only [tok', ss']; rw [htEq]; cases b <;> rfl,
              by cases b <;> assumption, hpend.cNext_le, hsig⟩
          let cp' := match slot with
            | .left => { cp with leftSlot := ss' }
            | .right => { cp with rightSlot := ss' }
          have hcp' : cp'.pk.length ≤ reqCap ∧ cp'.ctxIss.length ≤ reqCap ∧
              ActUnlinkSlotWithin maxCred nfCap reqCap comCap b cp'.leftSlot ∧
              ActUnlinkSlotWithin maxCred nfCap reqCap comCap b cp'.rightSlot := by
            cases slot
            · exact ⟨hpk, hctx, hss', hRInv⟩
            · exact ⟨hpk, hctx, hLInv, hss'⟩
          have hset := length_encList_set_eq encActUnlinkSimPair st.pairs pid cp cp' hget
          have hL := hcp'.2.2.1.enc_le
          have hR := hcp'.2.2.2.enc_le
          have hpk' := hcp'.1
          have hctx' := hcp'.2.1
          have hcpEnc : (encActUnlinkSimPair cp').length ≤
              24 * comCap + 22 * reqCap + 12 * nfCap + 33 * (encNat maxCred).length + 96 := by
            enc_len [encActUnlinkSimPair_apply]
          refine ⟨⟨hInv.iss_ok, hInv.pool_ok, hInv.spend_ok, fun p hp => ?_⟩, ?_⟩
          · rcases mem_list_set_pair hp with h | rfl
            · exact hInv.pairs_ok p h
            · exact hcp'
          · change (encActUnlinkSimState { st with pairs := st.pairs.set pid cp' }).length ≤ _
            enc_len [encActUnlinkSimState_apply, actUnlinkStateGrowth]
        · simp only [hc] at hStep
          supp_cases hStep [OracleComp.support]
          exact ⟨hInv, Nat.le_add_right _ _⟩

/-- Unified hidden-bit word-level runner executing `A n ck` against `actUnlinkSimHandlerWord`
and outputting `decide (guess = b)`. -/
def runActUnlinkSimWord (cfg : WordActConfig)
    (doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool))
    (doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool)))
    (doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool)))
    (A : WordActUnlinkAdversary) (n : ℕ) (ck : List Bool) :
    FunctionOracleComp Unit Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let b : Bool := decide (coin.val = 1)
  let (guess, _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (actUnlinkSimHandlerWord cfg n ck b (doCommit n ck) (doIssueProve n ck) (doSpendProve n ck)))
    (A n ck)).run ⟨[], [], [], []⟩
  return decide (guess = b)

/-- `runActUnlinkSimWord` is uniform strict oracle PPT in `(n, ck)` whenever `A` is uniform
strict oracle PPT, the commitment and proving callbacks are uniform strict oracle PPT, and
commitment callbacks return outputs of polynomially bounded length. -/
theorem isOraclePPTOn_runActUnlinkSimWord (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    (hCom : IsOraclePPTOn (encProd (encProd encUnary encBits) encActComMsg)
      (encProd encNat encBits) fun p => doCommit p.1.1 p.1.2 p.2)
    (hIss : IsOraclePPTOn
      (encProd (encProd encUnary encBits) (encProd encNat encActIssueStmt))
      (encSilentOption encBits) fun p => doIssueProve p.1.1 p.1.2 p.2.1 p.2.2)
    (hSp : IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux))))
      (encSilentOption encBits) fun p => doSpendProve p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {cCom dCom : ℕ}
    (hComLen : ∀ (n : ℕ) (ck : List Bool) (m : ActComMsg (List Bool) (List Bool))
      (r : ℕ × List Bool), r ∈ OracleComp.support (doCommit n ck m) →
      (encNat r.1).length ≤ cCom * (n + ck.length + (encActComMsg m).length + 1) ^ dCom ∧
      r.2.length ≤ cCom * (n + ck.length + (encActComMsg m).length + 1) ^ dCom)
    {A : WordActUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (runActUnlinkSimWord cfg doCommit doIssueProve doSpendProve A) := by
  obtain ⟨qC, qD, hqb⟩ := hA.query_bounds
  obtain ⟨nfC, nfD, hnfLen⟩ := cfg.nfSecretGen_ppt.length_le
  obtain ⟨mcC, mcD, hmcLen⟩ := cfg.maxCredit_polyTime.polyBounded_length.exists_le
  obtain ⟨decC, decD, hdecLen⟩ :=
    actUnlinkQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hnfLen hmcLen hdecLen
  let encCaller := encProd (encProd encUnary encBits) encBool
  let budget (a : (ℕ × List Bool) × Bool) : ℕ := qC * (a.1.1 + a.1.2.length + 2) ^ qD
  let nfCap (a : (ℕ × List Bool) × Bool) : ℕ := nfC * (a.1.1 + 1) ^ nfD
  let reqCap (a : (ℕ × List Bool) × Bool) : ℕ := decC * (budget a + 1) ^ decD
  let credCap (a : (ℕ × List Bool) × Bool) : ℕ := mcC * (a.1.1 + 1) ^ mcD
  let comCap (a : (ℕ × List Bool) × Bool) : ℕ :=
    cCom * (a.1.1 + a.1.2.length + 2 * nfCap a + 2 * reqCap a + credCap a + 5) ^ dCom
  let growth (a : (ℕ × List Bool) × Bool) : ℕ :=
    64 * comCap a + 64 * reqCap a + 32 * nfCap a + 80 * credCap a + 256
  have hrun := hA.on.run_interpret_preprocess_open_of_budget
    (input := encCaller) (operationEncoding := encUnit) (stateEncoding := encActUnlinkSimState)
    (handler := fun a req st =>
      actUnlinkSimHandlerWord cfg a.1.1 a.1.2 a.2
        (doCommit a.1.1 a.1.2) (doIssueProve a.1.1 a.1.2) (doSpendProve a.1.1 a.1.2) req st)
    (prepare := fun a => a.1)
    (initial := fun _ => (⟨[], [], [], []⟩ : ActUnlinkSimState wordActCarriers))
    (budget := budget)
    (growth := growth)
    (by dsimp only [encCaller]; realize_ppt)
    (isOraclePPTOn_actUnlinkSimHandlerWord cfg hCom hIss hSp)
    (ComputableInPolyTime.const _)
    (by dsimp only [budget, encCaller]; realize_ppt)
    (fun a => (hqb a.1.1 a.1.2).1)
    (fun a => (hqb a.1.1 a.1.2).2)
    (fun a _ st =>
      ActUnlinkStateWithin (cfg.maxCredit a.1.1) (nfCap a) (reqCap a) (comCap a) a.2 st)
    (fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
    (by
      have hpoly : ComputableInPolyTime growth encCaller encUnary := by
        dsimp only [growth, comCap, credCap, reqCap, nfCap, budget, encCaller]
        realize_ppt
      exact hpoly.polyBounded)
    (fun a _ req st _ hreqLen hInv res hRes => by
      have hDec : (encActUnlinkQuery (actUnlinkQueryDecoder.decode req.2)).length ≤ reqCap a :=
        (hdecLen req.2).trans (Nat.mul_le_mul_left decC (Nat.pow_le_pow_left (by omega) decD))
      have hComBound : ∀ m : ActComMsg (List Bool) (List Bool),
          m.nfSec.length ≤ nfCap a → m.ctxIss.length ≤ reqCap a → m.credit ≤ cfg.maxCredit a.1.1 →
          ∀ r ∈ OracleComp.support (doCommit a.1.1 a.1.2 m),
            (encNat r.1).length ≤ comCap a ∧ r.2.length ≤ comCap a := by
        intro m hmn hmc hmcr r hr
        obtain ⟨h1, h2⟩ := hComLen a.1.1 a.1.2 m r hr
        have hcr : (encNat m.credit).length ≤ credCap a :=
          (length_encNat_mono hmcr).trans (hmcLen a.1.1)
        have hml : (encActComMsg m).length ≤ 2 * nfCap a + 2 * reqCap a + credCap a + 4 := by
          enc_len [encActComMsg_apply]
        have hpow := Nat.mul_le_mul_left cCom (Nat.pow_le_pow_left
          (show a.1.1 + a.1.2.length + (encActComMsg m).length + 1 ≤
              a.1.1 + a.1.2.length + 2 * nfCap a + 2 * reqCap a + credCap a + 5 by omega) dCom)
        exact ⟨h1.trans hpow, h2.trans hpow⟩
      obtain ⟨hInv', hGro⟩ := actUnlinkSimHandlerWord_preserves_and_growth cfg
        le_rfl (hnfLen a.1.1) hComBound req st hDec hInv res hRes
      have hmc := hmcLen a.1.1
      refine ⟨hInv', hGro.trans ?_⟩
      dsimp only [actUnlinkStateGrowth, growth, credCap, nfCap]
      omega)
  have hCoin : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBool
      (fun _ : ℕ × List Bool =>
        (fun coin : Fin 2 => decide (coin.val = 1)) <$>
          ProbOracleComp.sample (ProbComp.unifFin 1)) :=
    ((isPPTOn_fixedDyadicDraw (encProd encUnary encBits) 1 ⟨1, rfl⟩).map
      (ComputableInPolyTime.of_finite (encIn := encFinite (Fin 2)) (encOut := encBool)
        (fun coin : Fin 2 => decide (coin.val = 1)))).isOraclePPTOn
  have hbody : IsOraclePPTOn (encProd encUnary encBits) encBool (fun p => do
      let b ← (fun coin : Fin 2 => decide (coin.val = 1)) <$>
        ProbOracleComp.sample (ProbComp.unifFin 1)
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (actUnlinkSimHandlerWord cfg p.1 p.2 b
            (doCommit p.1 p.2) (doIssueProve p.1 p.2) (doSpendProve p.1 p.2)))
        (A p.1 p.2)).run ⟨[], [], [], []⟩
      return decide (res.1 = b)) := by
    refine IsOraclePPTOn.bind_with hCoin ?_
    refine IsOraclePPTOn.bind_with hrun ?_
    realize_ppt
  exact hbody.congr fun p _ oracle s => by
    simp only [runActUnlinkSimWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_sample, PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]

/-- External query bound for `actUnlinkSimHandlerWord`. -/
theorem actUnlinkSimHandlerWord_isQueryBounded (cfg : WordActConfig)
    (n : ℕ) (ck : List Bool) (b : Bool)
    {doCommit : ActComMsg (List Bool) (List Bool) → FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    {kc kp : ℕ}
    (hCom : ∀ m, (doCommit m).IsQueryBounded kc)
    (hIss : ∀ cid s, (doIssueProve cid s).IsQueryBounded kp)
    (hSp : ∀ c1 c2 s aux, (doSpendProve c1 c2 s aux).IsQueryBounded kp)
    (req : Unit × List Bool) (st : ActUnlinkSimState wordActCarriers) :
    (actUnlinkSimHandlerWord cfg n ck b doCommit doIssueProve doSpendProve req st).IsQueryBounded
      (kc + kp) := by
  dsimp only [actUnlinkSimHandlerWord]
  refine (OracleComp.isCostBounded_map_iff ..).mpr ?_
  have hNf : (ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool)
      (cfg.nfSecretGen n)).IsQueryBounded 0 :=
    ProbOracleComp.isCostBounded_sample _ _
  cases actUnlinkQueryDecoder.decode req.2 <;> dsimp only [actUnlinkSimStep]
  · split <;> try exact .pure _ _
    exact hNf.bind_zero_left fun _ => (hCom _).bind fun _ =>
      (hIss _ _).bind_zero_right fun pf? => by cases pf? <;> exact .pure _ 0
  · rename_i iid resp
    rcases st.issPending[iid]? with _ | _ | pi <;> dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _
  · rename_i tid chal debit
    rcases st.pool[tid]? with _ | _ | pt <;> dsimp only <;> try exact .pure _ _
    split <;> try exact .pure _ _
    exact hNf.bind_zero_left fun _ => (hCom _).bind fun _ =>
      (hSp _ _ _ _).bind_zero_right fun pf? => by cases pf? <;> exact .pure _ 0
  · rename_i psid resp
    rcases st.spendPending[psid]? with _ | _ | pps <;> dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _
  · rename_i tid0 tid1
    split <;> try exact .pure _ _
    rcases st.pool[tid0]? with _ | _ | pt0 <;> rcases st.pool[tid1]? with _ | _ | pt1 <;>
      dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _
  · rename_i pid slot chal debit
    rcases st.pairs[pid]? with _ | cp <;> dsimp only <;> try exact .pure _ _
    simp only [ActUnlinkSimPair.match_slot]
    rcases (cp.getSlot slot).status with tok | p <;> dsimp only <;> try exact .pure _ _
    split <;> try exact .pure _ _
    exact hNf.bind_zero_left fun _ => (hCom _).bind fun _ =>
      (hSp _ _ _ _).bind_zero_right fun pf? => by cases pf? <;> exact .pure _ 0
  · rename_i pid slot resp
    rcases st.pairs[pid]? with _ | cp <;> dsimp only <;> try exact .pure _ _
    simp only [ActUnlinkSimPair.match_slot]
    rcases (cp.getSlot slot).status with tok | p <;> dsimp only <;> try exact .pure _ _
    split <;> exact .pure _ _

/-- External query bound for `runActUnlinkSimWord`. -/
theorem runActUnlinkSimWord_isQueryBounded (cfg : WordActConfig)
    {doCommit : ℕ → List Bool → ActComMsg (List Bool) (List Bool) →
      FunctionOracleComp Unit (ℕ × List Bool)}
    {doIssueProve : ℕ → List Bool → ℕ → ActIssueStmt (List Bool) (List Bool) →
      FunctionOracleComp Unit (Option (List Bool))}
    {doSpendProve : ℕ → List Bool → ℕ → ℕ →
      ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      ActSpendAux wordActCarriers → FunctionOracleComp Unit (Option (List Bool))}
    {kc kp : ℕ}
    (hCom : ∀ n ck m, (doCommit n ck m).IsQueryBounded kc)
    (hIss : ∀ n ck cid s, (doIssueProve n ck cid s).IsQueryBounded kp)
    (hSp : ∀ n ck c1 c2 s aux, (doSpendProve n ck c1 c2 s aux).IsQueryBounded kp)
    (A : WordActUnlinkAdversary) (n : ℕ) (ck : List Bool) {Q : ℕ}
    (hQ : (A n ck).IsQueryBounded Q) :
    (runActUnlinkSimWord cfg doCommit doIssueProve doSpendProve A n ck).IsQueryBounded
      ((kc + kp) * Q) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun coin => ?_
  have hh := actUnlinkSimHandlerWord_isQueryBounded cfg n ck (decide (coin.val = 1))
    (hCom n ck) (hIss n ck) (hSp n ck)
  exact (ProbOracleComp.simulateState_isQueryBounded _ hh hQ _).bind_pure

end StateGrowth

end Cslib.Crypto.AnonymousToken.MintPresent
