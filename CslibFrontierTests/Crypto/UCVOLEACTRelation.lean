/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Relation
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Executable Relation and Conservation-Bridge Tests for VOLE-ACT (`actNIZKRel`)

Strict private `module` test suite exercising
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Relation.lean`:

1. **Issuance relation boundaries (`actNIZKRel_issue_valid_and_boundaries`)**: accepts valid
   `amt = 5 < 16`, applies `actNIZKRel_eq_true_iff`, and rejects `amt = 0`, `amt = 16`, mismatched
   commitments (empty commitment and canonical `amt = 13` encoding `validStmt ++ [true]`), and a
   genuinely non-canonical encoding (`validStmt ++ [false]`, whose trailing `false` decodes to the
   same valid `amt = 5` statement while re-encoding differently).
2. **Spend `(V1)`–`(V4)` boundaries (`actNIZKRel_spend_valid_and_v1_v2_v3_v4_boundaries`)**:
   accepts valid spends (including `t + x = 18 ≥ 16` when `t, x, t', d < 16` separately), and
   separately rejects bad signature `(V1)`, bad change commitment `(V2)`, isolated `(V3)` balance
   mismatch (with matching change commitment), truncated-subtraction underflow `d > t + x`,
   isolated `t = 16`, `x = 16`, and `d = 16` bounds, and `(V4)` carry overflow `t' = 16`.
3. **Extracted conservation bridge and `validTrace` (`actNIZKRel_conservation_bridge_and_trace`)**:
   applies `actNIZKRel_issue_to_conservation` and `actNIZKRel_spend_to_conservation` to accepted
   `actNIZKRel` witnesses and verifies `Conservation.validTrace` and credit balance.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCVOLEACTRelation

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.VOLEACT
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### Concrete PPT commitment and signature test fixtures -/

private def echoCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure []
  eval _ _ msg _ := msg
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by fun_prop

private def echoSig : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (by simpa only [ProbComp.eval_pure] using hsig)
    simp

private def toyCfg : VOLEACTConfig where
  com := echoCom
  sig := echoSig
  nullifierSample _ := pure [true, false]
  maxCredit _ := 16
  ctxBound _ := 8
  stmtBound _ := 512
  witBound _ := 512
  proofBound _ := 64
  anonReqBound _ := 512
  anonRepBound _ := 512

private abbrev toyCtx : List Bool := [true]
private abbrev toyNf0 : List Bool := [true, false]
private abbrev toyNf1 : List Bool := [false, true]
private abbrev toyPK : List Bool := [true]

/-! ### 1. Issuance relation boundaries -/

private theorem actNIZKRel_issue_valid_and_boundaries :
    let c5 := actCom toyCfg 0 [] toyNf0 toyCtx 5 []
    let c0 := actCom toyCfg 0 [] toyNf0 toyCtx 0 []
    let c16 := actCom toyCfg 0 [] toyNf0 toyCtx 16 []
    let validStmt := encActNIZKStmt ([], .issue ⟨toyCtx, c5, 5⟩)
    let validWit := encProofWitness (.issue ⟨toyNf0, []⟩)
    -- Little-endian `encNat 5 = [true, false, true]`, so appending `false` decodes to the same
    -- valid `amt = 5` statement while failing the canonical round-trip check; appending `true`
    -- canonically encodes `amt = 13` (a commitment mismatch against `c5`).
    let nonCanonStmt := validStmt ++ [false]
    actNIZKRel toyCfg 0 validStmt validWit = true ∧
      (∃ ck stmt wit, validStmt = encActNIZKStmt (ck, stmt) ∧
        validWit = encProofWitness wit ∧
        Unlinkability.validStatement (toyCfg.com.openingCommitment 0)
          Conservation.wordTag (toyCfg.sig.toScheme 0) (toyCfg.maxCredit 0)
          ck stmt wit = true) ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .issue ⟨toyCtx, c0, 0⟩)) validWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .issue ⟨toyCtx, c16, 16⟩)) validWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .issue ⟨toyCtx, [], 5⟩)) validWit = false ∧
      actNIZKRel toyCfg 0 (validStmt ++ [true]) validWit = false ∧
      actNIZKStmtDecoder.decode nonCanonStmt = ([], .issue ⟨toyCtx, c5, 5⟩) ∧
      encActNIZKStmt (actNIZKStmtDecoder.decode nonCanonStmt) ≠ nonCanonStmt ∧
      actNIZKRel toyCfg 0 nonCanonStmt validWit = false := by
  intro c5 c0 c16 validStmt validWit nonCanonStmt
  have hok : actNIZKRel toyCfg 0 validStmt validWit = true := by decide
  have hnonDec : actNIZKStmtDecoder.decode nonCanonStmt = ([], .issue ⟨toyCtx, c5, 5⟩) := by
    have hnat5 : Decoder.nat.decode (encNat 5 ++ [false]) = 5 := by decide
    simp only [nonCanonStmt, validStmt, encActNIZKStmt, actNIZKStmtDecoder, Decoder.pair,
      Decoder.bits, Decoder.map, proofStatementDecoder, proofStatementEquivSum,
      encOfEquiv_apply, encSum_inl, issueStmtDecoder, encIssueStmt_apply, encProd_apply,
      encBits_apply, id_eq, Equiv.coe_fn_mk, List.append_assoc, undelimit_delimit_append,
      dropDelimited_delimit_append, List.cons_append, Decoder.sum, List.headD_cons,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons, hnat5]
    rfl
  exact ⟨hok, (actNIZKRel_eq_true_iff toyCfg 0 validStmt validWit).mp hok,
    by decide, by decide, by decide, by decide, hnonDec, by decide, by decide⟩

/-! ### 2. Spend relation `(V1)`–`(V4)`, isolated `(V3)`, underflow, and bound checks -/

private theorem actNIZKRel_spend_valid_and_v1_v2_v3_v4_boundaries :
    let oldCom := actCom toyCfg 0 [] toyNf0 toyCtx 5 []
    let oldSig := Conservation.wordTag oldCom 0
    let newCom := actCom toyCfg 0 [] toyNf1 toyCtx 2 []
    let badBalCom := actCom toyCfg 0 [] toyNf1 toyCtx 3 []
    let zeroCom := actCom toyCfg 0 [] toyNf1 toyCtx 0 []
    let goodStmt := encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, newCom⟩)
    let goodWit := encProofWitness (.spend ⟨5, [], 0, oldSig, toyNf1, 2, []⟩)
    let badSigWit := encProofWitness (.spend ⟨5, [], 0, [], toyNf1, 2, []⟩)
    -- Isolated `(V3)`: `badBalCom` matches `t' = 3` so `(V2)` holds, only `t' = t + x - d` fails.
    let badBalStmt := encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, badBalCom⟩)
    let badBalWit := encProofWitness (.spend ⟨5, [], 0, oldSig, toyNf1, 3, []⟩)
    -- Truncated subtraction underflow: `t = 5, x = 0, d = 6` (`5 + 0 - 6 = 0` in `ℕ`).
    let underflowStmt := encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 6, zeroCom⟩)
    let underflowWit := encProofWitness (.spend ⟨5, [], 0, oldSig, toyNf1, 0, []⟩)
    -- Isolated `(V4)` bounds: `t = 16`, `x = 16`, `d = 16` (`10 + 8 - 16 = 2`), and carry `16/15`.
    let hiCom := actCom toyCfg 0 [] toyNf0 toyCtx 10 []
    let hiSig := Conservation.wordTag hiCom 8
    let ovfCom := actCom toyCfg 0 [] toyNf1 toyCtx 16 []
    let okHiCom := actCom toyCfg 0 [] toyNf1 toyCtx 15 []
    let com16 := actCom toyCfg 0 [] toyNf0 toyCtx 16 []
    actNIZKRel toyCfg 0 goodStmt goodWit = true ∧
      actNIZKRel toyCfg 0 goodStmt badSigWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, []⟩)) goodWit =
        false ∧
      actNIZKRel toyCfg 0 badBalStmt badBalWit = false ∧
      actNIZKRel toyCfg 0 underflowStmt underflowWit = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 1, okHiCom⟩))
        (encProofWitness (.spend ⟨16, [], 0, Conservation.wordTag com16 0, toyNf1, 15, []⟩)) =
        false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 1, okHiCom⟩))
        (encProofWitness (.spend ⟨0, [], 16,
          Conservation.wordTag (actCom toyCfg 0 [] toyNf0 toyCtx 0 []) 16, toyNf1, 15, []⟩)) =
        false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 16, newCom⟩))
        (encProofWitness (.spend ⟨10, [], 8, hiSig, toyNf1, 2, []⟩)) = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 2, ovfCom⟩))
        (encProofWitness (.spend ⟨10, [], 8, hiSig, toyNf1, 16, []⟩)) = false ∧
      actNIZKRel toyCfg 0 (encActNIZKStmt ([], .spend ⟨toyPK, toyCtx, toyNf0, 3, okHiCom⟩))
        (encProofWitness (.spend ⟨10, [], 8, hiSig, toyNf1, 15, []⟩)) = true := by
  decide

/-! ### 3. Conservation bridges and `Conservation.validTrace` witness -/

private theorem actNIZKRel_conservation_bridge_and_trace :
    let oldCom := actCom toyCfg 0 [] toyNf0 toyCtx 5 []
    let oldSig := Conservation.wordTag oldCom 0
    let newCom := actCom toyCfg 0 [] toyNf1 toyCtx 2 []
    let ireq : Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
      { ctx := toyCtx, amount := 5, commitment := oldCom, nullifier := toyNf0, opening := [] }
    let sreq : Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) :=
      { ctx := toyCtx, nullifier := toyNf0, debit := 3, refund := 2, changeCommitment := newCom,
        oldCredit := 5, oldOpening := [], oldRefund := 0, signature := oldSig,
        newNullifier := toyNf1, newCredit := 2, newOpening := [] }
    Conservation.acceptLocal (actCom toyCfg 0 []) Conservation.wordTag (toyCfg.sig.toScheme 0)
        toyPK (.issue ireq) = true ∧
      ACTMQ.requestInRange (Sig := List Bool) (toyCfg.maxCredit 0) (.issue ireq) = true ∧
      Conservation.acceptLocal (actCom toyCfg 0 []) Conservation.wordTag (toyCfg.sig.toScheme 0)
        toyPK (.spend sreq) = true ∧
      ACTMQ.requestInRange (toyCfg.maxCredit 0) (.spend sreq) = true ∧
      Conservation.validTrace (actCom toyCfg 0 []) Conservation.wordTag (toyCfg.sig.toScheme 0)
        toyPK [.issue ireq, .spend sreq] = true ∧
      Conservation.spentDebit [.issue ireq, .spend sreq] toyCtx = 3 ∧
      Conservation.issuedAmount [.issue ireq, .spend sreq] toyCtx +
        Conservation.grantedRefund [.issue ireq, .spend sreq] toyCtx = 7 := by
  intro oldCom oldSig newCom ireq sreq
  have hIss := actNIZKRel_issue_to_conservation toyCfg 0 [] toyPK toyCtx oldCom toyNf0 [] 5
    (by decide)
  have hSp := actNIZKRel_spend_to_conservation toyCfg 0 [] toyPK toyCtx toyNf0 newCom 3 2
    ⟨5, [], 0, oldSig, toyNf1, 2, []⟩ (by decide) (by decide)
  refine ⟨hIss.1, hIss.2, hSp.1, hSp.2, ?_, ?_, ?_⟩
  · simp only [Conservation.validTrace, Conservation.validTraceFrom, Conservation.acceptRequest,
      Conservation.hasSpentNullifier, List.nil_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.not_false, Bool.and_true, Bool.and_eq_true]
    exact ⟨hIss.1, hSp.1⟩
  · simp [Conservation.spentDebit, Conservation.spendsIn, Conservation.spends, sreq]
  · simp [Conservation.issuedAmount, Conservation.issuesIn, Conservation.grantedRefund,
      Conservation.spendsIn, Conservation.spends, ireq, sreq]

end CslibFrontierTests.Crypto.UCVOLEACTRelation
