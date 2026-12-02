/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken
meta import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken

/-!
# Behavioral and Strict-PPT Tests for `fact` (`AnonymousCreditToken`)

Dedicated test suite for the note-faithful `(V4)` ideal anonymous credit token functionality
`fact` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken.lean`), covering:

1. Positive-grant issuance (`1 ≤ amt < maxCredit κ`) and zero-grant rejection (`amt = 0`).
2. Exact `(V4)` separate credit/refund range boundary (`maxCredit = 16`, `newCredit = 15`,
   `refund = 1` accepted; `newCredit = 16` rejected; `refund = 16` rejected).
3. Overdraft rejection and reachable zero-balance note vs. absent consumed handle distinction.
4. Single-use note consumption blocking concurrent double-spends on the same note handle.
5. Context isolation across distinct contexts.
6. Corrupt-client credential pool sharing, honest-client isolation, and `ACTState.Inv` conservation.
7. Reachable immediate spend-view equality under matched admissible submissions (with differing
   private spend entries, nonempty backdoor/issuer views before and after `spendRefund`, and
   relabeled successor state equality via `factOnInput_zero_spendRefund_mapSpendPrivate`).
8. Binary `WordPort` concrete wire encodings, empty-word decoder conventions, round-trips,
   `fact_polyBounded`, and `fact_isPPT` with exponential `maxCredit κ = 2 ^ κ`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace Cslib.Crypto.Protocols.UC.Tests.UCAnonymousCreditToken

open Turing.MultiTapeTM

private def testMax (_ : ℕ) : ℕ := 16
private def testCtx (_ : ℕ) : ℕ := 4

private theorem fact_issue_spend_refund_and_zero_grant_rejected :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let zeroGrant := factOnInput testMax testCtx 1 (.issueReq ctx 0) s0
    let tooLarge := factOnInput testMax testCtx 1 (.issueReq ctx 16) s0
    let absentSpend := factOnInput testMax testCtx 1 (.spendReq 0 ctx 1) s0
    let rIss := factOnInput testMax testCtx 1 (.issueReq ctx 10) s0
    let sDec := (factOnInput testMax testCtx 0 (.issueDecide 0 true) rIss.2).2
    let sFunded := (factOnBackdoor testMax (.deliverIssue 0) sDec).2
    let issRes := (factOnInput testMax testCtx 1 (.pollIssue 0) sFunded).1
    let overdraft := factOnInput testMax testCtx 1 (.spendReq 0 ctx 11) sFunded
    let rSp := factOnInput testMax testCtx 1 (.spendReq 0 ctx 6) sFunded
    let issSpendView := (factOnInput testMax testCtx 0 .pollPendingSpend rSp.2).1
    let sRef := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 3)) rSp.2).2
    let sSpent := (factOnBackdoor testMax (.deliverSpend 0) sRef).2
    let spRes := (factOnInput testMax testCtx 1 (.pollSpend 0) sSpent).1
    zeroGrant = (none, s0) ∧
    tooLarge = (none, s0) ∧
    absentSpend = (none, s0) ∧
    s0.noteOf 1 0 ctx = none ∧
    rIss.1 = some (.issueId 0) ∧
    issRes = some (.issueResult (some 0)) ∧
    sFunded.noteOf 1 0 ctx = some ⟨0, some 1, 10, 0, ctx⟩ ∧
    sFunded.balanceOf 1 ctx = 10 ∧
    overdraft = (none, sFunded) ∧
    rSp.1 = some (.spendId 0) ∧
    issSpendView = some (.pendingSpend 0 ctx 6) ∧
    spRes = some (.spendResult (some ⟨1, 3⟩)) ∧
    sSpent.noteOf 1 0 ctx = none ∧
    sSpent.noteOf 1 1 ctx = some ⟨1, some 1, 4, 3, ctx⟩ ∧
    sSpent.balanceOf 1 ctx = 7 ∧
    sSpent.totalSpent = 6 ∧
    sSpent.totalGranted = 13 ∧
    sSpent.totalOutstanding = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fact_v4_separate_credit_refund_boundary :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 15) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let rSp0 := factOnInput testMax testCtx 1 (.spendReq 0 ctx 0) s3
    let badRef := factOnInput testMax testCtx 0 (.spendRefund 0 (some 16)) rSp0.2
    let s4 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1)) rSp0.2).2
    let s5 := (factOnBackdoor testMax (.deliverSpend 0) s4).2
    let badChange := factOnInput testMax testCtx 1 (.spendReq 1 ctx 0) s5
    let rSp1 := factOnInput testMax testCtx 1 (.spendReq 1 ctx 1) s5
    let s6 := (factOnInput testMax testCtx 0 (.spendRefund 1 (some 15)) rSp1.2).2
    let s7 := (factOnBackdoor testMax (.deliverSpend 1) s6).2
    rSp0.1 = some (.spendId 0) ∧
    badRef = (none, rSp0.2) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 0) s5).1 = some (.spendResult (some ⟨1, 1⟩)) ∧
    s5.noteOf 1 1 ctx = some ⟨1, some 1, 15, 1, ctx⟩ ∧
    s5.balanceOf 1 ctx = 16 ∧
    badChange = (none, s5) ∧
    rSp1.1 = some (.spendId 1) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 1) s7).1 = some (.spendResult (some ⟨3, 15⟩)) ∧
    s7.noteOf 1 3 ctx = some ⟨3, some 1, 15, 15, ctx⟩ ∧
    s7.balanceOf 1 ctx = 30 ∧
    s7.Inv testMax := by
  have h0 : ({ secParam := 2, corrupt := ∅ } : ACTState 2).Inv testMax :=
    ACTState.inv_init testMax 2 ∅
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [true] 15)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 1 (.spendReq 0 [true] 0)
  have h5 := h4.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 1))
  have h6 := h5.onBackdoor (.deliverSpend 0)
  have h7 := h6.onInput (ctxBound := testCtx) 1 (.spendReq 1 [true] 1)
  have h8 := h7.onInput (ctxBound := testCtx) 0 (.spendRefund 1 (some 15))
  have h9 := h8.onBackdoor (.deliverSpend 1)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h9⟩

private theorem fact_concurrent_double_spend_blocked :
    let ctx : List Bool := [false]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let s4 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 3) s3).2
    let s5 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 3) s4).2
    let s6 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 0)) s5).2
    let s7 := (factOnInput testMax testCtx 0 (.spendRefund 1 (some 0)) s6).2
    let s8 := (factOnBackdoor testMax (.deliverSpend 0) s7).2
    let s9 := (factOnBackdoor testMax (.deliverSpend 1) s8).2
    (factOnInput testMax testCtx 1 (.pollSpend 0) s9).1 = some (.spendResult (some ⟨1, 0⟩)) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 1) s9).1 = some (.spendResult none) ∧
    s8.noteOf 1 0 ctx = none ∧
    s9.balanceOf 1 ctx = 7 ∧
    s9.totalSpent = 3 ∧
    s9.totalSpent ≤ s9.totalGranted := by
  have h0 : ({ secParam := 2, corrupt := ∅ } : ACTState 2).Inv testMax :=
    ACTState.inv_init testMax 2 ∅
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [false] 10)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 1 (.spendReq 0 [false] 3)
  have h5 := h4.onInput (ctxBound := testCtx) 1 (.spendReq 0 [false] 3)
  have h6 := h5.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 0))
  have h7 := h6.onInput (ctxBound := testCtx) 0 (.spendRefund 1 (some 0))
  have hcons := h7.deliverSpend_consumes_note (sid := 0) (noteId := 0) (debit := 3) (r := 0)
    (idx := 0) (ctx := [false]) (client := 1) (old := ⟨0, some 1, 10, 0, [false]⟩)
    rfl rfl rfl (by decide)
  have h8 := h7.onBackdoor (.deliverSpend 0)
  have h9 := h8.onBackdoor (.deliverSpend 1)
  exact ⟨rfl, rfl, hcons.2 1 [false], rfl, rfl, h9.spent_le_granted⟩

private theorem fact_context_isolation :
    let ctx₁ : List Bool := [true]
    let ctx₂ : List Bool := [false]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnBackdoor testMax (.deliverIssue 0)
      (factOnInput testMax testCtx 0 (.issueDecide 0 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx₁ 8) s0).2).2).2
    let s2 := (factOnBackdoor testMax (.deliverIssue 1)
      (factOnInput testMax testCtx 0 (.issueDecide 1 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx₂ 5) s1).2).2).2
    let wrongCtx := factOnInput testMax testCtx 1 (.spendReq 0 ctx₂ 2) s2
    let s3 := (factOnBackdoor testMax (.deliverSpend 0)
      (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1))
        (factOnInput testMax testCtx 1 (.spendReq 0 ctx₁ 3) s2).2).2).2
    wrongCtx = (none, s2) ∧
    s3.balanceOf 1 ctx₁ = 6 ∧
    s3.balanceOf 1 ctx₂ = 5 ∧
    s3.noteOf 1 2 ctx₂ = some ⟨2, some 1, 5, 0, ctx₂⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem fact_corrupt_pool_transfer_and_conservation :
    let ctx : List Bool := [true, true]
    let s0 : ACTState 3 := { secParam := 2, corrupt := {1, 2} }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let honestBlocked := factOnInput testMax testCtx 3 (.spendReq 0 ctx 1) s3
    let s4 := (factOnInput testMax testCtx 2 (.spendReq 0 ctx 7) s3).2
    let s5 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 2)) s4).2
    let s6 := (factOnBackdoor testMax (.deliverSpend 0) s5).2
    s3.balanceOf 2 ctx = 10 ∧
    honestBlocked = (none, s3) ∧
    (factOnInput testMax testCtx 2 (.pollSpend 0) s6).1 = some (.spendResult (some ⟨1, 2⟩)) ∧
    s6.noteOf 1 1 ctx = some ⟨1, none, 3, 2, ctx⟩ ∧
    s6.balanceOf 1 ctx = 5 ∧
    s6.totalSpent = 7 ∧
    s6.totalGranted = 12 ∧
    s6.totalSpent ≤ s6.totalGranted := by
  have h0 : ({ secParam := 2, corrupt := ({1, 2} : Finset (Fin 4)) } : ACTState 3).Inv testMax :=
    ACTState.inv_init testMax 2 {1, 2}
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [true, true] 10)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 2 (.spendReq 0 [true, true] 7)
  have h5 := h4.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 2))
  have h6 := h5.onBackdoor (.deliverSpend 0)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h6.spent_le_granted⟩

private theorem fact_zero_balance_note_vs_absent_handle :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let s1 := (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2
    let s2 := (factOnInput testMax testCtx 0 (.issueDecide 0 true) s1).2
    let s3 := (factOnBackdoor testMax (.deliverIssue 0) s2).2
    let s4 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 10) s3).2
    let s5 := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 0)) s4).2
    let sZero := (factOnBackdoor testMax (.deliverSpend 0) s5).2
    sZero.Inv testMax ∧
    sZero.noteOf 1 1 ctx = some ⟨1, some 1, 0, 0, ctx⟩ ∧
    sZero.noteOf 1 0 ctx = none ∧
    sZero.balanceOf 1 ctx = 0 ∧
    (factOnInput testMax testCtx 1 (.spendReq 1 ctx 0) sZero).1 = some (.spendId 1) ∧
    factOnInput testMax testCtx 1 (.spendReq 0 ctx 0) sZero = (none, sZero) := by
  have h0 : ({ secParam := 2, corrupt := ∅ } : ACTState 2).Inv testMax :=
    ACTState.inv_init testMax 2 ∅
  have h1 := h0.onInput (ctxBound := testCtx) 1 (.issueReq [true] 10)
  have h2 := h1.onInput (ctxBound := testCtx) 0 (.issueDecide 0 true)
  have h3 := h2.onBackdoor (.deliverIssue 0)
  have h4 := h3.onInput (ctxBound := testCtx) 1 (.spendReq 0 [true] 10)
  have h5 := h4.onInput (ctxBound := testCtx) 0 (.spendRefund 0 (some 0))
  have h6 := h5.onBackdoor (.deliverSpend 0)
  exact ⟨h6, rfl, rfl, rfl, rfl, rfl⟩

private theorem fact_immediate_spend_views_swap_equal :
    let ctx : List Bool := [true]
    let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
    let sA := (factOnBackdoor testMax (.deliverIssue 0)
      (factOnInput testMax testCtx 0 (.issueDecide 0 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2).2).2
    let sFunded := (factOnBackdoor testMax (.deliverIssue 1)
      (factOnInput testMax testCtx 0 (.issueDecide 1 true)
        (factOnInput testMax testCtx 2 (.issueReq ctx 7) sA).2).2).2
    let s12 := (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4)
      (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4) sFunded).2).2
    let s21 := (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4)
      (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4) sFunded).2).2
    let s12' := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1)) s12).2
    let s21' := (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1)) s21).2
    sFunded.Inv testMax ∧
    s12.spendReqs ≠ s21.spendReqs ∧
    (factOnBackdoor testMax .poll s12).1 = (factOnBackdoor testMax .poll s21).1 ∧
    (factOnBackdoor testMax .poll s12).1 =
      .snapshot [] [⟨0, ctx, 4, none⟩, ⟨1, ctx, 4, none⟩] ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend s12).1 =
      (factOnInput testMax testCtx 0 .pollPendingSpend s21).1 ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend s12).1 = some (.pendingSpend 0 ctx 4) ∧
    s12'.spendReqs[0]? = some ⟨.decided (some 1) 0 ctx 4, 1⟩ ∧
    s21'.spendReqs[0]? = some ⟨.decided (some 1) 2 ctx 4, 2⟩ ∧
    (factOnBackdoor testMax .poll s12').1 = (factOnBackdoor testMax .poll s21').1 ∧
    (factOnBackdoor testMax .poll s12').1 =
      .snapshot [] [⟨0, ctx, 4, some (some 1)⟩, ⟨1, ctx, 4, none⟩] ∧
    (factOnInput testMax testCtx 0 .pollPendingSpend s12').1 = some (.pendingSpend 1 ctx 4) ∧
    (factOnInput testMax testCtx 0 (.spendRefund 0 (some 1))
        (s12.mapSpendPrivate (fun _ => 0) (fun _ => 0))).2 =
      s12'.mapSpendPrivate (fun _ => 0) (fun _ => 0) := by
  dsimp only
  let ctx : List Bool := [true]
  let s0 : ACTState 2 := { secParam := 2, corrupt := ∅ }
  have h0 : s0.Inv testMax := ACTState.inv_init testMax 2 ∅
  have h1 := ((h0.onInput (ctxBound := testCtx) 1 (.issueReq ctx 10)).onInput
    (ctxBound := testCtx) 0 (.issueDecide 0 true)).onBackdoor (.deliverIssue 0)
  have hFunded := ((h1.onInput (ctxBound := testCtx) 2 (.issueReq ctx 7)).onInput
    (ctxBound := testCtx) 0 (.issueDecide 1 true)).onBackdoor (.deliverIssue 1)
  let sALit : ACTState 2 :=
    { secParam := 2, corrupt := ∅, totalGranted := 10,
      issueReqs := [⟨.finalized (some 0), 1⟩], notes := [⟨0, some 1, 10, 0, ctx⟩] }
  have hsA : (factOnBackdoor testMax (.deliverIssue 0)
      (factOnInput testMax testCtx 0 (.issueDecide 0 true)
        (factOnInput testMax testCtx 1 (.issueReq ctx 10) s0).2).2).2 = sALit := rfl
  let sLit : ACTState 2 :=
    { secParam := 2, corrupt := ∅, totalGranted := 17,
      issueReqs := [⟨.finalized (some 0), 1⟩, ⟨.finalized (some 2), 2⟩],
      notes := [⟨2, some 2, 7, 0, ctx⟩, ⟨0, some 1, 10, 0, ctx⟩] }
  have hsF : (factOnBackdoor testMax (.deliverIssue 1)
      (factOnInput testMax testCtx 0 (.issueDecide 1 true)
        (factOnInput testMax testCtx 2 (.issueReq ctx 7) sALit).2).2).2 = sLit := rfl
  rw [hsA, hsF] at hFunded ⊢
  have hsw := factOnInput_spendReq_swap_views testMax testCtx sLit
    (i := 1) (j := 2) (by decide) (by decide) (nid₁ := 0) (nid₂ := 2)
    (ctx := ctx) (debit := 4)
    (note₁ := ⟨0, some 1, 10, 0, ctx⟩) (note₂ := ⟨2, some 2, 7, 0, ctx⟩)
    (by decide) rfl rfl (by decide) (by decide)
  let s12Lit : ACTState 2 :=
    { sLit with spendReqs := [⟨.pending 0 ctx 4, 1⟩, ⟨.pending 2 ctx 4, 2⟩] }
  let s21Lit : ACTState 2 :=
    { sLit with spendReqs := [⟨.pending 2 ctx 4, 2⟩, ⟨.pending 0 ctx 4, 1⟩] }
  have hs12 : (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4)
      (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4) sLit).2).2 = s12Lit := rfl
  have hs21 : (factOnInput testMax testCtx 1 (.spendReq 0 ctx 4)
      (factOnInput testMax testCtx 2 (.spendReq 2 ctx 4) sLit).2).2 = s21Lit := rfl
  rw [hs12, hs21] at hsw ⊢
  have hne : s12Lit.spendReqs ≠ s21Lit.spendReqs := fun h => by
    have hc := congrArg (fun l : List (ACTSpendEntry 2) =>
      l[0]?.map fun e : ACTSpendEntry 2 => e.client.val) h
    simp [s12Lit, s21Lit] at hc
  exact ⟨hFunded, hne, hsw.1, rfl, hsw.2, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [factOnInput_zero_spendRefund_mapSpendPrivate]⟩

-- Pin concrete wire bit-lists and empty-word decoder conventions independently of `decode_enc`.
#guard (actBackPort 2).query .poll == [false]
#guard (actBackPort 2).query (.deliverIssue 1) == [true, false, true]
#guard (actBackPort 2).query (.deliverSpend 2) == [true, true, false, true]
#guard (actInputPort 2).query (.issueReq [true] 1) == [false, true, true, false, true]
#guard (actInputPort 2).reply (.issueResult (some 2)) == [true, false, true, false, true]
#guard (actInputPort 2).reply (.spendResult (some ⟨1, 3⟩)) ==
  [true, true, true, false, true, true, true, false, true, true]
#guard (actBackPort 2).queryDecoder.decode [] == .poll
#guard (actInputPort 2).queryDecoder.decode [] == .issueReq [] 0
#guard (actBackPort 2).queryDecoder.decode [true, true, false, true] == .deliverSpend 2
#guard (actInputPort 2).replyDecoder.decode
  [true, true, true, false, true, true, true, false, true, true] == .spendResult (some ⟨1, 3⟩)

private theorem fact_wordPort_roundtrips :
    (actPartyPort 2).queryDecoder.decode
        ((actPartyPort 2).query (1, .spendReq 5 [true] (2 ^ 64 + 7))) =
          (1, .spendReq 5 [true] (2 ^ 64 + 7)) ∧
    (actInputPort 2).replyDecoder.decode
        ((actInputPort 2).reply (.issueResult (some 42))) = .issueResult (some 42) ∧
    (actInputPort 2).replyDecoder.decode
        ((actInputPort 2).reply (.spendResult (some ⟨17, 2 ^ 64 + 5⟩))) =
          .spendResult (some ⟨17, 2 ^ 64 + 5⟩) ∧
    (actBackPort 2).queryDecoder.decode
        ((actBackPort 2).query (.deliverSpend 99)) = .deliverSpend 99 :=
  ⟨(actPartyPort 2).queryDecoder.decode_enc _,
   (actInputPort 2).replyDecoder.decode_enc _,
   (actInputPort 2).replyDecoder.decode_enc _,
   (actBackPort 2).queryDecoder.decode_enc _⟩

private theorem fact_polyBounded_and_exponential_isPPT :
    (fact 2 (fun κ => 2 ^ κ) (fun κ => κ + 8)).toProtocol.PolyBounded 0 ∧
    (fact 2 (fun κ => 2 ^ κ) (fun κ => κ + 8)).toProtocol.IsPPT
      (actPartyPort 2) (actBackPort 2) :=
  ⟨fact_polyBounded 2 _ _,
   (fact_isPPT 2 ComputableInPolyTime.binary_two_pow (by fun_prop)).toProtocol⟩

end Cslib.Crypto.Protocols.UC.Tests.UCAnonymousCreditToken
