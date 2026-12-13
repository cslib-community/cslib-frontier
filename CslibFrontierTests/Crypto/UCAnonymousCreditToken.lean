/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken
import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK

/-!
# UC anonymous credit token and anonymous channel NIZK tests
-/

set_option linter.privateModule false

/-!
## Behavioral and Strict-PPT Tests for `fact` (`AnonymousCreditToken`)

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
8. Binary `WordPort` concrete wire encodings, empty-word decoder conventions, and `fact_isPPT` with
   exponential `maxCredit κ = 2 ^ κ`.
-/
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
    sFunded.totalOutstanding = 10 ∧
    overdraft = (none, sFunded) ∧
    rSp.1 = some (.spendId 0) ∧
    issSpendView = some (.pendingSpend 0 ctx 6) ∧
    spRes = some (.spendResult (some ⟨1, 3⟩)) ∧
    sSpent.noteOf 1 0 ctx = none ∧
    sSpent.noteOf 1 1 ctx = some ⟨1, some 1, 4, 3, ctx⟩ ∧
    sSpent.totalSpent = 6 ∧
    sSpent.totalGranted = 13 ∧
    sSpent.totalOutstanding = 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
    s5.totalOutstanding = 16 ∧
    badChange = (none, s5) ∧
    rSp1.1 = some (.spendId 1) ∧
    (factOnInput testMax testCtx 1 (.pollSpend 1) s7).1 = some (.spendResult (some ⟨3, 15⟩)) ∧
    s7.noteOf 1 3 ctx = some ⟨3, some 1, 15, 15, ctx⟩ ∧
    s7.totalOutstanding = 30 ∧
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
    s9.totalOutstanding = 7 ∧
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
    s3.noteOf 1 1 ctx₁ = some ⟨1, some 1, 5, 1, ctx₁⟩ ∧
    s3.noteOf 1 2 ctx₂ = some ⟨2, some 1, 5, 0, ctx₂⟩ ∧
    s3.totalOutstanding = 11 :=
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
    s3.noteOf 2 0 ctx = some ⟨0, none, 10, 0, ctx⟩ ∧
    honestBlocked = (none, s3) ∧
    (factOnInput testMax testCtx 2 (.pollSpend 0) s6).1 = some (.spendResult (some ⟨1, 2⟩)) ∧
    s6.noteOf 1 1 ctx = some ⟨1, none, 3, 2, ctx⟩ ∧
    s6.totalOutstanding = 5 ∧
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
    sZero.totalOutstanding = 0 ∧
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

-- Pin concrete wire bit-lists, reply lengths, and empty-word decoder conventions via the public
-- module API (without `meta import` or `#guard`).
private theorem fact_wordPort_wire_and_reply_len :
    (actBackPort 2).query .poll = [false] ∧
    (actBackPort 2).query (.deliverIssue 1) = [true, false, true] ∧
    (actBackPort 2).query (.deliverSpend 2) = [true, true, false, true] ∧
    (actInputPort 2).query (.issueReq [true] 1) = [false, true, true, false, true] ∧
    (actInputPort 2).reply (.issueResult (some 2)) = [true, false, true, false, true] ∧
    (actInputPort 2).reply (.spendResult (some ⟨1, 3⟩)) =
      [true, true, true, false, true, true, true, false, true, true] ∧
    ((actBackPort 2).reply .ack).length = 1 ∧
    ((actPartyPort 2).reply (some (.issueId 0))).length = 2 ∧
    (actBackPort 2).queryDecoder.decode [] = .poll ∧
    (actInputPort 2).queryDecoder.decode [] = .issueReq [] 0 ∧
    (actBackPort 2).queryDecoder.decode [true, true, false, true] = .deliverSpend 2 ∧
    (actInputPort 2).replyDecoder.decode
      [true, true, true, false, true, true, true, false, true, true] =
      .spendResult (some ⟨1, 3⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fact_exponential_isPPT :
    (fact 2 (fun κ => 2 ^ κ) (fun κ => κ + 8)).toProtocol.IsPPT
      (actPartyPort 2) (actBackPort 2) :=
  (fact_isPPT 2 ComputableInPolyTime.binary_two_pow (by fun_prop)).toProtocol

end Cslib.Crypto.Protocols.UC.Tests.UCAnonymousCreditToken

/-!
## Behavioral and Strict-PPT Tests for `fanon` and `fnizk`

Non-vacuous behavioral tests, concurrency and anonymity checks, and concrete strict-PPT
instantiations for:

1. `fanon` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean`): anonymous
   handles, client-identity stripping, private reply routing, request/reply domain cutoffs, and
   concrete `fanon_isPPT` instantiation.
2. `fnizk` (`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean`): valid/invalid witness
   gating, completeness without re-extraction, consistency, witness extractability, mismatched and
   overlength fresh verification witnesses, rejected-pair delivery guard, interleaved two-client
   concurrent proving and verifying (from empty initial state) with completed-but-unread
   persistence, prover-anonymity backdoor equality, and concrete `fnizk_isPPT` instantiation.
-/
namespace Cslib.Crypto.Protocols.UC.Tests.UCAnonNIZK

open Turing.MultiTapeTM

/-! ### 1. `fanon` behavioral and domain-cutoff tests -/

private def lenLe (b : ℕ → ℕ) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ b κ)

private theorem fanon_two_clients_anonymous_and_routed :
    let dom := lenLe (fun κ => κ + 4)
    let s0 : AnonState 2 := { secParam := 2 }
    let r1 := fanonOnInput dom dom 1 (.sendReq [true, false]) s0
    let r2 := fanonOnInput dom dom 2 (.sendReq [true, false]) r1.2
    let sSwap1 := (fanonOnInput dom dom 2 (.sendReq [true, false]) s0).2
    let sSwap2 := (fanonOnInput dom dom 1 (.sendReq [true, false]) sSwap1).2
    let backA := (fanonOnBackdoor .poll r2.2).1
    let backB := (fanonOnBackdoor .poll sSwap2).1
    let d0 := (fanonOnBackdoor (.deliverReq 0) r2.2).2
    let d1 := (fanonOnBackdoor (.deliverReq 1) d0).2
    let iss0 := (fanonOnInput dom dom 0 .pollReq d1).1
    let rep0 := (fanonOnInput dom dom 0 (.sendReply 0 [false]) d1).2
    let iss1 := (fanonOnInput dom dom 0 .pollReq rep0).1
    let rep1 := (fanonOnInput dom dom 0 (.sendReply 1 [true]) rep0).2
    let rel0 := (fanonOnBackdoor (.deliverReply 0) rep1).2
    let rel1 := (fanonOnBackdoor (.deliverReply 1) rel0).2
    r1.1 = some (.handle 0) ∧
    r2.1 = some (.handle 1) ∧
    backA = backB ∧
    backA = .snapshot [(0, [true, false]), (1, [true, false])] [] ∧
    iss0 = some (.req 0 [true, false]) ∧
    iss1 = some (.req 1 [true, false]) ∧
    (fanonOnInput dom dom 1 (.pollReply 0) rel1).1 = some (.reply [false]) ∧
    (fanonOnInput dom dom 2 (.pollReply 0) rel1).1 = none ∧
    (fanonOnInput dom dom 2 (.pollReply 1) rel1).1 = some (.reply [true]) ∧
    (fanonOnInput dom dom 1 (.pollReply 1) rel1).1 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fanon_rejects_oversized_request_and_reply :
    let dom := lenLe (fun _ => 1)
    let s0 : AnonState 2 := { secParam := 0 }
    let s1 := (fanonOnInput dom dom 1 (.sendReq [true]) s0).2
    let s2 := (fanonOnBackdoor (.deliverReq 0) s1).2
    fanonOnInput dom dom 1 (.sendReq [true, false]) s0 = (none, s0) ∧
    fanonOnInput dom dom 0 (.sendReply 0 [true, false]) s2 = (none, s2) :=
  ⟨rfl, rfl⟩

/-! ### 2. `fnizk` three-rule, concurrency, persistence, and anonymity tests -/

/-- Concrete NP relation: `wit` equals `stmt`. -/
private def eqRel (_ : ℕ) (stmt wit : List Bool) : Bool :=
  decide (stmt = wit)

private theorem fnizk_three_rule_lifecycle :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let badProve := fnizkOnInput eqRel b b b 1 (.prove [true] [false]) s0
    let r1 := fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0
    let back1 := (fnizkOnBackdoor eqRel b b .poll r1.2).1
    let s2 := (fnizkOnBackdoor eqRel b b (.deliverProof 0 [false, true]) r1.2).2
    let p1 := (fnizkOnInput eqRel b b b 1 (.pollProof 0) s2).1
    let p2 := (fnizkOnInput eqRel b b b 2 (.pollProof 0) s2).1
    let r3 := fnizkOnInput eqRel b b b 2 (.verify [true] [false, true]) s2
    let s4 := (fnizkOnBackdoor eqRel b b (.deliverVerify 0 none) r3.2).2
    let vComp := (fnizkOnInput eqRel b b b 2 (.pollVerify 0) s4).1
    let s5 := (fnizkOnInput eqRel b b b 2 (.verify [true] [true, true]) s4).2
    let s6 := (fnizkOnBackdoor eqRel b b (.deliverVerify 1 none) s5).2
    let vSoundNone := (fnizkOnInput eqRel b b b 2 (.pollVerify 1) s6).1
    let s7 := (fnizkOnInput eqRel b b b 2 (.verify [true] [true, true]) s6).2
    let s8 := (fnizkOnBackdoor eqRel b b (.deliverVerify 2 (some [true])) s7).2
    let vCons := (fnizkOnInput eqRel b b b 2 (.pollVerify 2) s8).1
    let s9 := (fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s8).2
    let s10 := (fnizkOnBackdoor eqRel b b (.deliverProof 1 [true, true]) s9).2
    let s11 := (fnizkOnInput eqRel b b b 2 (.verify [false] [true]) s10).2
    let s12 := (fnizkOnBackdoor eqRel b b (.deliverVerify 3 (some [false])) s11).2
    let vExt := (fnizkOnInput eqRel b b b 2 (.pollVerify 3) s12).1
    badProve = (none, s0) ∧
    r1.1 = some (.proveHandle 0) ∧
    back1 = .pending [(0, [true])] [] ∧
    p1 = some (.proof [false, true]) ∧
    p2 = none ∧
    r3.1 = some (.verifyHandle 0) ∧
    vComp = some (.verified true) ∧
    vSoundNone = some (.verified false) ∧
    vCons = some (.verified false) ∧
    s10.pendingProves = [(1, [true])] ∧
    vExt = some (.verified true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fnizk_mismatched_and_overlength_fresh_witness :
    let sb := fun _ => 4
    let wb := fun _ => 1
    let pb := fun _ => 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let s1 := (fnizkOnInput eqRel sb wb pb 2 (.verify [true] [false]) s0).2
    let s2 := (fnizkOnBackdoor eqRel wb pb (.deliverVerify 0 (some [false])) s1).2
    let s3 := (fnizkOnInput eqRel sb wb pb 2 (.verify [true, false] [false]) s2).2
    let s4 := (fnizkOnBackdoor eqRel wb pb (.deliverVerify 1 (some [true, false])) s3).2
    (fnizkOnInput eqRel sb wb pb 2 (.pollVerify 0) s2).1 = some (.verified false) ∧
    (fnizkOnInput eqRel sb wb pb 2 (.pollVerify 1) s4).1 = some (.verified false) :=
  ⟨rfl, rfl⟩

private theorem fnizk_concurrent_prove_interleaved_and_unread_persistence :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let r1 := fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0
    let r2 := fnizkOnInput eqRel b b b 2 (.prove [false] [false]) r1.2
    let backBoth := (fnizkOnBackdoor eqRel b b .poll r2.2).1
    let s3 := (fnizkOnBackdoor eqRel b b (.deliverProof 1 [true, false]) r2.2).2
    let r4 := fnizkOnInput eqRel b b b 1 (.prove [true, true] [true, true]) s3
    let s5 := (fnizkOnBackdoor eqRel b b (.deliverProof 0 [false, true]) r4.2).2
    r1.1 = some (.proveHandle 0) ∧
    r2.1 = some (.proveHandle 1) ∧
    backBoth = .pending [(0, [true]), (1, [false])] [] ∧
    r4.1 = some (.proveHandle 2) ∧
    s5.proveEntries[1]? = some { owner := 2, phase := .delivered [true, false] } ∧
    (fnizkOnInput eqRel b b b 2 (.pollProof 1) s5).1 = some (.proof [true, false]) ∧
    (fnizkOnInput eqRel b b b 1 (.pollProof 1) s5).1 = none ∧
    (fnizkOnInput eqRel b b b 1 (.pollProof 0) s5).1 = some (.proof [false, true]) := by
  let b := fun κ => κ + 4
  let s0 : NIZKState 2 := { secParam := 2 }
  let r1 := fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0
  let r2 := fnizkOnInput eqRel b b b 2 (.prove [false] [false]) r1.2
  let s3 := (fnizkOnBackdoor eqRel b b (.deliverProof 1 [true, false]) r2.2).2
  have hp3 : s3.proveEntries[1]? = some { owner := 2, phase := .delivered [true, false] } := rfl
  have hp4 := NIZKState.delivered_prove_onInput eqRel b b b hp3 1 (.prove [true, true] [true, true])
  have hp5 := NIZKState.delivered_prove_onBackdoor eqRel b b hp4 (.deliverProof 0 [false, true])
  exact ⟨rfl, rfl, rfl, rfl, hp5, rfl, rfl, rfl⟩

private theorem fnizk_concurrent_verify_interleaved_and_unread_persistence :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let rv0 := fnizkOnInput eqRel b b b 1 (.verify [true] [false, true]) s0
    let rv1 := fnizkOnInput eqRel b b b 2 (.verify [false] [true, false]) rv0.2
    let backBoth := (fnizkOnBackdoor eqRel b b .poll rv1.2).1
    let sv1 := (fnizkOnBackdoor eqRel b b (.deliverVerify 1 (some [false])) rv1.2).2
    let rv2 := fnizkOnInput eqRel b b b 1 (.verify [true, true] [true]) sv1
    let sv3 := (fnizkOnBackdoor eqRel b b (.deliverVerify 0 none) rv2.2).2
    rv0.1 = some (.verifyHandle 0) ∧
    rv1.1 = some (.verifyHandle 1) ∧
    backBoth = .pending [] [(0, [true], [false, true]), (1, [false], [true, false])] ∧
    rv2.1 = some (.verifyHandle 2) ∧
    sv3.verifyEntries[1]? = some { owner := 2, phase := .settled true } ∧
    (fnizkOnInput eqRel b b b 2 (.pollVerify 1) sv3).1 = some (.verified true) ∧
    (fnizkOnInput eqRel b b b 1 (.pollVerify 0) sv3).1 = some (.verified false) ∧
    (fnizkOnInput eqRel b b b 1 (.pollVerify 1) sv3).1 = none ∧
    (fnizkOnInput eqRel b b b 2 (.pollVerify 0) sv3).1 = none := by
  let b := fun κ => κ + 4
  let s0 : NIZKState 2 := { secParam := 2 }
  let rv0 := fnizkOnInput eqRel b b b 1 (.verify [true] [false, true]) s0
  let rv1 := fnizkOnInput eqRel b b b 2 (.verify [false] [true, false]) rv0.2
  let sv1 := (fnizkOnBackdoor eqRel b b (.deliverVerify 1 (some [false])) rv1.2).2
  have hv1 : sv1.verifyEntries[1]? = some { owner := 2, phase := .settled true } := rfl
  have hv2 := NIZKState.settled_verify_onInput eqRel b b b hv1 1 (.verify [true, true] [true])
  have hv3 := NIZKState.settled_verify_onBackdoor eqRel b b hv2 (.deliverVerify 0 none)
  exact ⟨rfl, rfl, rfl, rfl, hv3, rfl, rfl, rfl, rfl⟩

private theorem fnizk_prover_anonymity_backdoor :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let sA := (fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0).2
    let sB := (fnizkOnInput eqRel b b b 2 (.prove [true] [true]) s0).2
    (fnizkOnBackdoor eqRel b b .poll sA).1 = (fnizkOnBackdoor eqRel b b .poll sB).1 :=
  rfl

/-! ### 3. Concrete strict-PPT instantiations -/

private theorem fanon_concrete_isPPT :
    (fanon 2 (lenLe (fun κ => κ + 4)) (lenLe (fun κ => κ + 4))).toProtocol.IsPPT
      (anonPartyPort 2) anonBackPort := by
  have hdom : ComputableInPolyTime (fun p : ℕ × List Bool => lenLe (fun κ => κ + 4) p.1 p.2)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.unary_le' (by fun_prop) (by fun_prop)
  exact (fanon_isPPT 2 hdom hdom).toProtocol

private theorem fnizk_concrete_isPPT :
    (fnizk 2 eqRel (fun κ => κ + 4) (fun κ => κ + 4) (fun κ => κ + 4)).toProtocol.IsPPT
      (nizkPartyPort 2) nizkBackPort := by
  have hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => eqRel κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  have hb : ComputableInPolyTime (fun κ : ℕ => κ + 4) encUnary encUnary := by fun_prop
  exact (fnizk_isPPT 2 hR hb hb hb).toProtocol

end Cslib.Crypto.Protocols.UC.Tests.UCAnonNIZK
