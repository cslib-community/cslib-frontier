/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK

/-!
# Behavioral and Strict-PPT Tests for `fanon` and `fnizk`

Non-vacuous behavioral tests, invariant checks, concurrency and anonymity checks, and concrete
strict-PPT instantiations for:

1. `fanon` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean`): anonymous
   handles, client-identity stripping, private reply routing, request/reply domain cutoffs, and
   concrete `fanon_isPPT` instantiation.
2. `fnizk` (`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean`): valid/invalid witness
   gating, completeness without re-extraction, consistency, witness extractability, mismatched and
   overlength fresh verification witnesses, rejected-pair delivery guard, interleaved two-client
   concurrent proving and verifying (from empty initial state) with completed-but-unread
   persistence, prover-anonymity backdoor invariance and equivariance, `NIZKState.Inv` preservation,
   and concrete `fnizk_isPPT` instantiation.
-/

set_option linter.privateModule false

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

private theorem fnizk_prover_anonymity_and_equivariance :
    let b := fun κ => κ + 4
    let s0 : NIZKState 2 := { secParam := 2 }
    let sA := (fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0).2
    let sB := (fnizkOnInput eqRel b b b 2 (.prove [true] [true]) s0).2
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let dA := (fnizkOnBackdoor eqRel b b (.deliverProof 0 [false]) sA).2
    (fnizkOnBackdoor eqRel b b .poll sA).1 = (fnizkOnBackdoor eqRel b b .poll sB).1 ∧
    (fnizkOnBackdoor eqRel b b .poll (sA.mapClients σ)).1 =
      (fnizkOnBackdoor eqRel b b .poll sA).1 ∧
    (fnizkOnBackdoor eqRel b b (.deliverProof 0 [false]) (sA.mapClients σ)).2 =
      dA.mapClients σ ∧
    (fnizkOnInput eqRel b b b (σ 1) (.pollProof 0) (dA.mapClients σ)).1 =
      (fnizkOnInput eqRel b b b 1 (.pollProof 0) dA).1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [fnizkOnBackdoor_mapClients]
  · rw [fnizkOnBackdoor_mapClients]
  · rw [fnizkOnInput_client_mapClients]

private theorem fnizk_invariants_exercise (κ : ℕ) :
    let b := fun k => k + 4
    let s0 : NIZKState 2 := { secParam := κ }
    let s1 := (fnizkOnInput eqRel b b b 1 (.prove [true] [true]) s0).2
    let s2 := (fnizkOnBackdoor eqRel b b (.deliverProof 0 [false]) s1).2
    s2.Inv eqRel b ∧
    (s2.verdict eqRel b [true] [false] none).1 = true ∧
    (∃ w, w.length ≤ b s2.secParam ∧ eqRel s2.secParam [true] w = true) := by
  dsimp only
  have h0 : ({ secParam := κ } : NIZKState 2).Inv eqRel (fun k => k + 4) :=
    NIZKState.inv_init eqRel (fun k => k + 4) κ
  have h1 := h0.onInput (stmtBound := fun k => k + 4) (proofBound := fun k => k + 4)
    1 (.prove [true] [true])
  have h2 := h1.onBackdoor (proofBound := fun k => k + 4) (.deliverProof 0 [false])
  have hmem : ([false], [true]) ∈
      (fnizkOnBackdoor eqRel (fun k => k + 4) (fun k => k + 4) (.deliverProof 0 [false])
        (fnizkOnInput eqRel (fun k => k + 4) (fun k => k + 4) (fun k => k + 4) 1
          (.prove [true] [true]) ({ secParam := κ } : NIZKState 2)).2).2.accepted := by
    simp [fnizkOnInput, fnizkOnBackdoor, eqRel, NIZKState.acceptsProof, NIZKState.lookupVerify]
  have hv := congrArg Prod.fst (NIZKState.verdict_of_accepted eqRel (fun k => k + 4) hmem none)
  have hs := NIZKState.settled_onBackdoor (R := eqRel) (witBound := fun k => k + 4)
    (proofBound := fun k => k + 4) (Or.inl ⟨rfl, hmem⟩) .poll
  exact ⟨h2, hv, h2.extractable_of_verdict_true (h2.verdict_of_settled hs none)⟩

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
