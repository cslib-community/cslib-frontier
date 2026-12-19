/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Hybrid

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Committed-AND Honest-Run Completeness

Defines the honest-delivery completeness environment `comAndHonestEnv` and proves that with no
corrupted parties (`C = ∅`), verifier `1 - sender` outputs `some (.andVerified sender idA idB idD)`
with probability `1` (`eval_exec_comAndHonestEnv`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.comAndHonestEnv`: explicit honest-delivery completeness environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_comAndHonestEnv`: honest-run completeness
  (`= PMF.pure true`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Honest-delivery completeness environment -/

private abbrev qExec := ProbOracleComp.query (spec := ComAndExecSpec)
private abbrev qBack (sender : Fin 2) (cmd : HComBackdoor) :=
  qExec (.inr (.inr (.inr (.inr ⟨sender, cmd⟩))))

private def deliverAuxComEnv (sender : Fin 2) (c κ idD : ℕ) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxComEnv sender c κ idD k
    let _ ← qBack sender (.deliverCommit (andRSlot c κ idD k))
    let _ ← qBack sender (.deliverCommit (andUSlot c κ idD k))
    pure ()

private def deliverAuxOpenEnv (sender : Fin 2) (c κ idD idA idB : ℕ) (es : List Bool) :
    ℕ → ProbOracleComp ComAndExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    deliverAuxOpenEnv sender c κ idD idA idB es k
    let e := es.getD k false
    let l1 := andLin1 c κ idD idA k e
    let t := match ← qBack sender (.queryOpen l1) with
      | .inr (.inr (.inr (some (.openedLin _ v)))) => v
      | _ => false
    let _ ← qBack sender (.deliverOpen l1)
    let _ ← qBack sender (.deliverOpen (andLin2 c κ idD idB k e t))
    pure ()

private def honestAfterChallengeEnv (sender : Fin 2) (c κ idA idB idD : ℕ) (es : List Bool) :
    ProbOracleComp ComAndExecSpec Bool := do
  let _ ← qExec (.inr (.inr (.inl (.deliverChallenge sender idD es))))
  deliverAuxOpenEnv sender c κ idD idA idB es κ
  let _ ← qExec (.inr (.inr (.inl (.finishVerify sender idD))))
  let out ← qExec (.inl (1 - sender, .queryAnd idA idB idD))
  return decide (out = some (.andVerified sender idA idB idD))

private def deliverComPhaseEnv (sender : Fin 2) (c κ idA idB idD : ℕ) :
    ProbOracleComp ComAndExecSpec Unit := do
  let _ ← qExec (.inr (.inr (.inl (.readProof sender idD))))
  let _ ← qBack sender (.deliverCommit idA)
  let _ ← qBack sender (.deliverCommit idB)
  let _ ← qBack sender (.deliverCommit idD)
  deliverAuxComEnv sender c κ idD κ

private def honestAfterProveEnv (sender : Fin 2) (c κ idA idB idD : ℕ) :
    ProbOracleComp ComAndExecSpec Bool := do
  deliverComPhaseEnv sender c κ idA idB idD
  match ← qExec (.inr (.inr (.inl (.sendChallenge sender idA idB idD)))) with
  | .inr (.inl (.challenge (some es))) => honestAfterChallengeEnv sender c κ idA idB idD es
  | _ => return false

/-- Explicit honest-delivery completeness environment exercising a complete committed-AND proof by
`sender` for `d = a && b` on distinct slots `(idA, idB, idD)`, returning `true` iff verifier
`1 - sender` outputs `some (.andVerified sender idA idB idD)`. -/
def comAndHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) (idA idB idD : ℕ) (a b : Bool) :
    Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun κ _ => do
    let _ ← qExec (.inl (sender, .commit idA a))
    let _ ← qExec (.inl (sender, .commit idB b))
    let _ ← qExec (.inl (sender, .commit idD (a && b)))
    let _ ← qExec (.inl (sender, .proveAnd idA idB idD))
    honestAfterProveEnv sender (cap κ) κ idA idB idD

/-! ### Pure delivery mirrors and completeness helpers -/

private def updBank (s : HCom2State) (sender : Fin 2) (f : HComState → HComState) : HCom2State :=
  { bank := Function.update s.bank sender (f (s.bank sender)) }

@[local simp]
private theorem updBank_self (s : HCom2State) (sender : Fin 2) (f : HComState → HComState) :
    (updBank s sender f).bank sender = f (s.bank sender) := Function.update_self ..

private theorem updBank_comp (s : HCom2State) (sender : Fin 2) (f g : HComState → HComState) :
    updBank (updBank s sender f) sender g = updBank s sender (fun b => g (f b)) := by
  simp [updBank]

private def commitBit (s : HCom2State) (sender : Fin 2) (id : ℕ) (v : Bool) : HCom2State :=
  updBank s sender fun bk => { bk with bits := Function.update bk.bits id (some v) }

private def deliverComBit (s : HCom2State) (sender : Fin 2) (id : ℕ) : HCom2State :=
  updBank s sender fun bk => { bk with comDelivered := Function.update bk.comDelivered id true }

private def updFlag {α : Type} [DecidableEq α] (f : α → Bool) (a b : ℕ → α) : ℕ → α → Bool
  | 0 => f
  | k + 1 => Function.update (Function.update (updFlag f a b k) (a k) true) (b k) true

private theorem updFlag_iff {α : Type} [DecidableEq α] (f : α → Bool) (a b : ℕ → α) :
    ∀ k x, updFlag f a b k x = true ↔ f x = true ∨ ∃ r < k, x = a r ∨ x = b r
  | 0, _ => by simp [updFlag]
  | k + 1, x => by
    dsimp only [updFlag]
    rcases eq_or_ne x (b k) with rfl | hb
    · exact iff_of_true (by simp) (Or.inr ⟨k, Nat.lt_succ_self k, Or.inr rfl⟩)
    · rcases eq_or_ne x (a k) with rfl | ha
      · update_simp
        exact iff_of_true rfl (Or.inr ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩)
      · update_simp
        simp only [updFlag_iff f a b k, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
          exists_eq_left, ha, hb, or_false]

private theorem recordAuxOpen_lookup (bank : HComState) (c κ idD idA idB : ℕ)
    (es tBits : List Bool) :
    ∀ k ≤ κ, ∀ r < k,
      (recordAuxOpen bank c κ idD idA idB es tBits k).opened
        (andLin1 c κ idD idA r (es.getD r false)) = some (tBits.getD r false) ∧
      (recordAuxOpen bank c κ idD idA idB es tBits k).opened
        (andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false)) = some false
  | 0, _, _, hr => (Nat.not_lt_zero _ hr).elim
  | k + 1, hk, r, hr => by
    dsimp only [recordAuxOpen]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · have ih := recordAuxOpen_lookup bank c κ idD idA idB es tBits k (Nat.le_of_succ_le hk) r hlt
      have hrκ : r < κ := Nat.lt_of_lt_of_le hr hk
      have hkκ : k < κ := Nat.lt_of_succ_le hk
      have hn11 : andLin1 c κ idD idA r (es.getD r false) ≠
          andLin1 c κ idD idA k (es.getD k false) := fun h => by
        cases h1 : es.getD r false <;> cases h2 : es.getD k false <;>
          simp only [andLin1, h1, h2, ↓reduceIte, Bool.false_eq_true, List.cons.injEq,
            reduceCtorEq, and_false] at h <;>
          exact Nat.ne_of_lt hlt (andRSlot_inj hrκ hkκ h.1).2
      have hn22 : andLin2 c κ idD idB r (es.getD r false) (tBits.getD r false) ≠
          andLin2 c κ idD idB k (es.getD k false) (tBits.getD k false) := fun h => by
        simp only [andLin2, List.cons.injEq] at h
        exact Nat.ne_of_lt hlt (andUSlot_inj hrκ hkκ h.1).2
      update_simp [andLin1_ne_andLin2, Ne.symm (andLin1_ne_andLin2 c κ _ _ _ _ _ _ _ _ _)] using ih
    · update_simp [andLin1_ne_andLin2]
      exact ⟨rfl, rfl⟩

private noncomputable def realStep (cap : ℕ → ℕ) (κ : ℕ)
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (s : ComAndHybridState × HCom2State) :
    PMF (ComAndExecSpec q × (ComAndHybridState × HCom2State)) :=
  Machine.closeEval (((corruptRouter ∅ (comAndProtocol cap κ ∅)).handle q).run s)

private theorem runWith_qbind {α : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {sρ sρ' : ComAndHybridState} {sσ sσ' : HCom2State} {r : ComAndExecSpec q}
    {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec α}
    (h : realStep cap κ q (sρ, sσ) = PMF.pure (r, (sρ', sσ'))) :
    ProbOracleComp.runWith (realStep cap κ)
      (ProbOracleComp.query (spec := ComAndExecSpec) q >>= k) (sρ, sσ) =
      ProbOracleComp.runWith (realStep cap κ) (k r) (sρ', sσ') := by
  simp only [runWith_norm, h, PMF.pure_bind]

private theorem runWith_qbind_map {α β : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {sρ : ComAndHybridState} {sσ : HCom2State} {m : PMF β}
    {f : β → ComAndExecSpec q × (ComAndHybridState × HCom2State)}
    {k : ComAndExecSpec q → ProbOracleComp ComAndExecSpec α}
    (h : realStep cap κ q (sρ, sσ) = m.map f) :
    ProbOracleComp.runWith (realStep cap κ)
      (ProbOracleComp.query (spec := ComAndExecSpec) q >>= k) (sρ, sσ) =
      m.bind fun b => ProbOracleComp.runWith (realStep cap κ) (k (f b).1) (f b).2 := by
  simp only [runWith_norm, h, pmf_norm]

private theorem runWith_pbind {α β : Type} {cap : ℕ → ℕ} {κ : ℕ}
    {c : ProbOracleComp ComAndExecSpec α} {k : α → ProbOracleComp ComAndExecSpec β}
    {sρ sρ' : ComAndHybridState} {sσ sσ' : HCom2State} {a : α}
    (h : ProbOracleComp.runWith (realStep cap κ) c (sρ, sσ) = PMF.pure (a, (sρ', sσ'))) :
    ProbOracleComp.runWith (realStep cap κ) (c >>= k) (sρ, sσ) =
      ProbOracleComp.runWith (realStep cap κ) (k a) (sρ', sσ') := by
  simp only [runWith_norm, h, PMF.pure_bind]

private theorem realStep_hcomBackdoor {cap : ℕ → ℕ} {κ : ℕ}
    (b : HCom2Backdoor) (sρ : ComAndHybridState) (sσ : HCom2State) :
    realStep cap κ (.inr (.inr (.inr (.inr b)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr (sσ.stepBackdoor b).1)), (sρ, (sσ.stepBackdoor b).2)) :=
  (closeEval_comAndProtocol_subNet cap κ ∅ (.inr b) (sρ, sσ)).trans (by rw [routedPure_inr])

private theorem realStep_deliverCommit {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {id : ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hab : (sσ.bank sender).aborted = false) (hbi : ((sσ.bank sender).bits id).isSome = true) :
    realStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .deliverCommit id⟩)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr none)), (sρ, deliverComBit sσ sender id)) := by
  refine (realStep_hcomBackdoor ⟨sender, .deliverCommit id⟩ sρ sσ).trans ?_
  simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, deliverComBit, updBank, hab, hbi,
    Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem realStep_deliverOpen {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {l : List ℕ}
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hab : (sσ.bank sender).aborted = false) (hop : ((sσ.bank sender).opened l).isSome = true) :
    realStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .deliverOpen l⟩)))) (sρ, sσ) =
      PMF.pure (.inr (.inr (.inr none)), (sρ, updBank sσ sender fun b =>
        { b with openDelivered := Function.update b.openDelivered l true })) := by
  refine (realStep_hcomBackdoor ⟨sender, .deliverOpen l⟩ sρ sσ).trans ?_
  simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, updBank, hab, hop,
    Bool.not_false, Bool.and_self, ↓reduceIte]

private theorem realStep_commit {cap : ℕ → ℕ} {κ : ℕ} {sender : Fin 2} {id : ℕ} (v : Bool)
    {sρ : ComAndHybridState} {sσ : HCom2State}
    (hid : id < cap κ) (hρn : (sρ.proverBits sender id).isNone = true)
    (hlt : id < (sσ.bank sender).cap) (hσn : (sσ.bank sender).bits id = none) :
    realStep cap κ (.inl (sender, .commit id v)) (sρ, sσ) =
      PMF.pure (none, (sρ.setBit sender id v, commitBit sσ sender id v)) := by
  refine (closeEval_real_commit (cap := cap) (κ := κ) (Finset.notMem_empty sender) id v sρ sσ).trans
    ?_
  simp only [hid, hρn, decide_true, Bool.and_self, ↓reduceIte, HCom2State.stepInput,
    HComState.stepSender, hlt, hσn, Option.isNone_none, commitBit, updBank]
  rfl

private theorem runWith_deliverAuxComEnv_real (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2) (idD : ℕ)
    (sρ : ComAndHybridState) (sσ : HCom2State) (hab : (sσ.bank sender).aborted = false) :
    ∀ k, (∀ r < k, ((sσ.bank sender).bits (andRSlot (cap κ) κ idD r)).isSome = true ∧
        ((sσ.bank sender).bits (andUSlot (cap κ) κ idD r)).isSome = true) →
      ProbOracleComp.runWith (realStep cap κ) (deliverAuxComEnv sender (cap κ) κ idD k) (sρ, sσ) =
        PMF.pure ((), (sρ, updBank sσ sender fun b =>
          { b with comDelivered :=
            updFlag b.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) k }))
  | 0, _ => by
    cases sσ
    simp [deliverAuxComEnv, updFlag, updBank, runWith_norm]
  | k + 1, hbits => by
    have ih := runWith_deliverAuxComEnv_real cap κ sender idD sρ sσ hab k fun r hr =>
      hbits r (Nat.lt_succ_of_lt hr)
    let s1 := updBank sσ sender fun b =>
      { b with comDelivered :=
        updFlag b.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) k }
    have hR := realStep_deliverCommit (cap := cap) (κ := κ) (sender := sender)
      (id := andRSlot (cap κ) κ idD k) (sρ := sρ) (sσ := s1)
      (by simp [s1, hab]) (by simp [s1, (hbits k (Nat.lt_succ_self k)).1])
    have hU := realStep_deliverCommit (cap := cap) (κ := κ) (sender := sender)
      (id := andUSlot (cap κ) κ idD k) (sρ := sρ)
      (sσ := deliverComBit s1 sender (andRSlot (cap κ) κ idD k))
      (by simp [deliverComBit, s1, hab])
      (by simp [deliverComBit, s1, (hbits k (Nat.lt_succ_self k)).2])
    dsimp only [deliverAuxComEnv]
    rw [runWith_pbind ih, runWith_qbind hR, runWith_qbind hU]
    simp only [runWith_norm, deliverComBit, s1, updBank_comp, updFlag]

private theorem runWith_deliverAuxOpenEnv_real (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    {idD idA idB : ℕ} (es tBits : List Bool) (sρ : ComAndHybridState) (sσ : HCom2State)
    (hab : (sσ.bank sender).aborted = false) :
    ∀ k, (∀ r < k,
        (sσ.bank sender).opened (andLin1 (cap κ) κ idD idA r (es.getD r false)) =
          some (tBits.getD r false) ∧
        (sσ.bank sender).opened
          (andLin2 (cap κ) κ idD idB r (es.getD r false) (tBits.getD r false)) = some false) →
      ProbOracleComp.runWith (realStep cap κ)
        (deliverAuxOpenEnv sender (cap κ) κ idD idA idB es k) (sρ, sσ) =
        PMF.pure ((), (sρ, updBank sσ sender fun b =>
          { b with openDelivered := (updFlag b.openDelivered
              (fun r => andLin1 (cap κ) κ idD idA r (es.getD r false))
              (fun r => andLin2 (cap κ) κ idD idB r (es.getD r false) (tBits.getD r false)) k) }))
  | 0, _ => by
    cases sσ
    simp [deliverAuxOpenEnv, updFlag, updBank, runWith_norm]
  | k + 1, hop => by
    have ih := runWith_deliverAuxOpenEnv_real cap κ sender es tBits sρ sσ hab k fun r hr =>
      hop r (Nat.lt_succ_of_lt hr)
    let f1 r := andLin1 (cap κ) κ idD idA r (es.getD r false)
    let f2 r := andLin2 (cap κ) κ idD idB r (es.getD r false) (tBits.getD r false)
    let s1 := updBank sσ sender fun b => { b with openDelivered := updFlag b.openDelivered f1 f2 k }
    have hl1 : (s1.bank sender).opened (f1 k) = some (tBits.getD k false) := by
      simpa [s1, f1] using (hop k (Nat.lt_succ_self k)).1
    have hl2 : (s1.bank sender).opened (f2 k) = some false := by
      simpa [s1, f2] using (hop k (Nat.lt_succ_self k)).2
    have hq1 :
        realStep cap κ (.inr (.inr (.inr (.inr ⟨sender, .queryOpen (f1 k)⟩)))) (sρ, s1) =
          PMF.pure (.inr (.inr (.inr (some (.openedLin (f1 k) (tBits.getD k false))))),
            (sρ, s1)) := by
      refine (realStep_hcomBackdoor ⟨sender, .queryOpen (f1 k)⟩ sρ s1).trans ?_
      simp only [HCom2State.stepBackdoor, HComState.stepBackdoor, hl1, Function.update_eq_self]
    have hd1 := realStep_deliverOpen (cap := cap) (κ := κ) (sender := sender) (l := f1 k)
      (sρ := sρ) (sσ := s1) (by simp [s1, hab]) (by simp [hl1])
    have hd2 := realStep_deliverOpen (cap := cap) (κ := κ) (sender := sender) (l := f2 k)
      (sρ := sρ) (sσ := updBank s1 sender fun b =>
        { b with openDelivered := Function.update b.openDelivered (f1 k) true })
      (by simp [s1, hab]) (by simp [hl2])
    dsimp only [deliverAuxOpenEnv]
    rw [runWith_pbind ih, runWith_qbind hq1, runWith_qbind hd1, runWith_qbind hd2]
    simp only [runWith_norm, s1, updBank_comp, updFlag, f1, f2]

private theorem runWith_honest_afterChallenge (cap : ℕ → ℕ) (sender : Fin 2)
    {idA idB idD : ℕ} (a b : Bool) (κ : ℕ) (rVec v : Fin κ → Bool)
    (sρ2 : ComAndHybridState) (sσ4 : HCom2State)
    (hprov : sρ2.proverProof sender idD = .committed idA idB (List.ofFn rVec) ∧
      sρ2.proverBits sender idA = some a)
    (hbits : (sσ4.bank sender).bits idA = some a ∧ (sσ4.bank sender).bits idB = some b ∧
      (sσ4.bank sender).bits idD = some (a && b) ∧
      ∀ r : Fin κ, (sσ4.bank sender).bits (andRSlot (cap κ) κ idD r.val) = some (rVec r) ∧
        (sσ4.bank sender).bits (andUSlot (cap κ) κ idD r.val) = some (rVec r && b))
    (hab4 : (sσ4.bank sender).aborted = false)
    (hcd4Sent : (sσ4.bank sender).comDelivered (extCap cap κ) = false) :
    (ProbOracleComp.runWith (realStep cap κ)
      (honestAfterChallengeEnv sender (cap κ) κ idA idB idD (List.ofFn v))
      (sρ2.setVerifier sender idD (.challenged idA idB (List.ofFn v)), sσ4)).map Prod.fst =
      PMF.pure true := by
  let sρ3 := sρ2.setVerifier sender idD (.challenged idA idB (List.ofFn v))
  let sρ4 := sρ3.setProver sender idD (.responded idA idB)
  let sσ5 := updBank sσ4 sender fun bk =>
    applyOpenAux bk (cap κ) κ idD idA idB a (List.ofFn rVec) (List.ofFn v) κ
  have hDeliv := closeEval_real_deliverChallenge (cap := cap) (κ := κ) (C := ∅)
    sender idD (List.ofFn v) sρ3 sσ4
  simp only [Finset.notMem_empty, sρ3, ComAndHybridState.proverProof_setVerifier,
    ComAndHybridState.proverBits_setVerifier, hprov.1, hprov.2, List.length_ofFn,
    Option.getD_some, ↓reduceIte] at hDeliv
  change realStep cap κ (.inr (.inr (.inl (.deliverChallenge sender idD (List.ofFn v)))))
    (sρ3, sσ4) = PMF.pure (.inr (.inl .ack), (sρ4, sσ5)) at hDeliv
  let tVec : Fin κ → Bool := fun r => rVec r ^^ ((List.ofFn v).getD r.val false && a)
  obtain ⟨_, _, h5cd, _, h5ab, h5op⟩ :=
    applyOpenAux_spec (sσ4.bank sender) (sσ4.bank sender) (cap κ) κ idD idA idB a b rVec
      (List.ofFn v) hbits.1 hbits.2.1 hbits.2.2.1 hbits.2.2.2 (fun _ => by split_ifs <;> rfl)
      κ le_rfl
  have h5op' : ∀ r < κ,
      (sσ5.bank sender).opened (andLin1 (cap κ) κ idD idA r ((List.ofFn v).getD r false)) =
        some ((List.ofFn tVec).getD r false) ∧
      (sσ5.bank sender).opened (andLin2 (cap κ) κ idD idB r ((List.ofFn v).getD r false)
        ((List.ofFn tVec).getD r false)) = some false := fun r hr => by
    simp only [sσ5, updBank_self, h5op, andLin1_not_user, andLin2_not_user,
      Bool.false_eq_true, ↓reduceIte]
    exact recordAuxOpen_lookup _ (cap κ) κ idD idA idB (List.ofFn v) (List.ofFn tVec) κ le_rfl r hr
  have hAuxOpen := runWith_deliverAuxOpenEnv_real cap κ sender (List.ofFn v) (List.ofFn tVec)
    sρ4 sσ5 (by simp [sσ5, h5ab, hab4]) κ h5op'
  let sσ6 := updBank sσ5 sender fun bk =>
    { bk with openDelivered := (updFlag bk.openDelivered
        (fun r => andLin1 (cap κ) κ idD idA r ((List.ofFn v).getD r false))
        (fun r => andLin2 (cap κ) κ idD idB r ((List.ofFn v).getD r false)
          ((List.ofFn tVec).getD r false)) κ) }
  have h6ab : (sσ6.bank sender).aborted = false := by simp [sσ6, sσ5, h5ab, hab4]
  have hev6 : evalVerifyAux (sσ6.bank sender) (cap κ) κ idD idA idB (List.ofFn v) κ = .accepted :=
    (evalVerifyAux_accepted_iff ..).mpr fun r hr =>
      ⟨(List.ofFn tVec).getD r false,
        by simpa [sσ6] using (updFlag_iff ..).mpr (Or.inr ⟨r, hr, Or.inl rfl⟩),
        by simpa [sσ6] using (h5op' r hr).1,
        by simpa [sσ6] using (updFlag_iff ..).mpr (Or.inr ⟨r, hr, Or.inr rfl⟩),
        by simpa [sσ6] using (h5op' r hr).2⟩
  have hFin := closeEval_real_finishVerify (cap := cap) (κ := κ) (C := ∅) sender idD sρ4 sσ6
    (by simp only [HComState.stepReceiver, h6ab, show (sσ6.bank sender).comDelivered (extCap cap κ)
      = false from by simp [sσ6, sσ5, h5cd, hcd4Sent], Bool.false_eq_true, ↓reduceIte])
  simp only [Finset.notMem_empty, sρ4, sρ3, ComAndHybridState.verifierProof_setProver,
    ComAndHybridState.verifierProof_setVerifier, Function.update_self, h6ab,
    Bool.false_eq_true, ↓reduceIte, hev6] at hFin
  let sρ5 := sρ4.setVerifier sender idD (.verified idA idB)
  have hQA := closeEval_real_queryAnd (cap := cap) (κ := κ) (Finset.notMem_empty (1 - sender))
    idA idB idD sρ5 sσ6
  simp only [sub_sub_cancel (1 : Fin 2) sender, sρ5, ComAndHybridState.verifierProof_setVerifier,
    Function.update_self, decide_true, Bool.and_self, ↓reduceIte] at hQA
  dsimp only [honestAfterChallengeEnv]
  rw [runWith_qbind hDeliv, runWith_pbind hAuxOpen, runWith_qbind hFin, runWith_qbind hQA]
  simp only [runWith_norm, pmf_norm, decide_true]

private theorem runWith_deliverComPhase (cap : ℕ → ℕ) (κ : ℕ) (sender : Fin 2)
    {idA idB idD : ℕ} (sρ : ComAndHybridState) (sσ : HCom2State)
    (hab : (sσ.bank sender).aborted = false)
    (hbA : ((sσ.bank sender).bits idA).isSome = true)
    (hbB : ((sσ.bank sender).bits idB).isSome = true)
    (hbD : ((sσ.bank sender).bits idD).isSome = true)
    (hbAux : ∀ r < κ, ((sσ.bank sender).bits (andRSlot (cap κ) κ idD r)).isSome = true ∧
      ((sσ.bank sender).bits (andUSlot (cap κ) κ idD r)).isSome = true) :
    let sσ3 := deliverComBit (deliverComBit (deliverComBit sσ sender idA) sender idB) sender idD
    ProbOracleComp.runWith (realStep cap κ)
      (deliverComPhaseEnv sender (cap κ) κ idA idB idD) (sρ, sσ) =
      PMF.pure ((), (sρ, updBank sσ3 sender fun bk =>
        { bk with comDelivered :=
            updFlag bk.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) κ })) := by
  intro sσ3
  have hRead := closeEval_real_readProof (cap := cap) (κ := κ) (C := ∅) sender idD sρ sσ
  have hdA := realStep_deliverCommit (cap := cap) (κ := κ) (sender := sender) (id := idA)
    (sρ := sρ) (sσ := sσ) hab hbA
  have hdB := realStep_deliverCommit (cap := cap) (κ := κ) (sender := sender) (id := idB)
    (sρ := sρ) (sσ := deliverComBit sσ sender idA) (by simp [deliverComBit, hab])
    (by simp [deliverComBit, hbB])
  have hdD := realStep_deliverCommit (cap := cap) (κ := κ) (sender := sender) (id := idD)
    (sρ := sρ) (sσ := deliverComBit (deliverComBit sσ sender idA) sender idB)
    (by simp [deliverComBit, hab]) (by simp [deliverComBit, hbD])
  have hAux := runWith_deliverAuxComEnv_real cap κ sender idD sρ sσ3
    (by simp [sσ3, deliverComBit, hab]) κ fun r hr => by
      simpa [sσ3, deliverComBit] using hbAux r hr
  dsimp only [deliverComPhaseEnv]
  rw [runWith_qbind hRead, runWith_qbind hdA, runWith_qbind hdB, runWith_qbind hdD, hAux]

private theorem runWith_honest_afterProve (cap : ℕ → ℕ) (sender : Fin 2)
    {idA idB idD : ℕ} (a b : Bool) (κ : ℕ) (rVec : Fin κ → Bool)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hAB : idA ≠ idB) (hAD : idA ≠ idD) (hBD : idB ≠ idD) :
    let sρ1 := ((({} : ComAndHybridState).setBit sender idA a).setBit sender idB b).setBit
      sender idD (a && b)
    let sσ1 := commitBit (commitBit (commitBit (HCom2State.init (extCap cap κ))
      sender idA a) sender idB b) sender idD (a && b)
    let sρ2 := sρ1.setProver sender idD (.committed idA idB (List.ofFn rVec))
    let sσ2 := updBank sσ1 sender fun bk => applyCommitAux bk (cap κ) κ idD b (List.ofFn rVec) κ
    (ProbOracleComp.runWith (realStep cap κ)
      (honestAfterProveEnv sender (cap κ) κ idA idB idD) (sρ2, sσ2)).map Prod.fst =
      PMF.pure true := by
  intro sρ1 sσ1 sρ2 sσ2
  have hExt : ∀ {id}, id < cap κ → extCap cap κ ≠ id := fun h => by grind
  have hbit_hi : ∀ id, cap κ ≤ id → (sσ1.bank sender).bits id = none := fun id hid => by
    simp [sσ1, commitBit, HCom2State.init, show id ≠ idA by omega, show id ≠ idB by omega,
      show id ≠ idD by omega]
  obtain ⟨_, h2cd, _, _, h2ab⟩ :=
    applyCommitAux_fields (sσ1.bank sender) (cap κ) κ idD b (List.ofFn rVec) κ
  obtain ⟨hbit_aux, hbit_other⟩ :=
    applyCommitAux_bits (sσ1.bank sender) (cap κ) κ idD b rVec
      (by simp [sσ1, commitBit, HCom2State.init, extCap]) hD
      (fun r _ => ⟨hbit_hi _ (le_andRSlot ..), hbit_hi _ (le_andUSlot ..)⟩) κ le_rfl
  have hbit_lt : ∀ id < cap κ, (sσ2.bank sender).bits id = (sσ1.bank sender).bits id :=
    fun id hid => by simpa [sσ2] using hbit_other id fun r _ => ⟨by grind, by grind⟩
  have hab2 : (sσ2.bank sender).aborted = false :=
    (congrArg HComState.aborted (updBank_self ..)).trans
      (h2ab.trans (by simp [sσ1, commitBit, HCom2State.init]))
  have hDelivPhase := runWith_deliverComPhase cap κ sender (idA := idA) (idB := idB) (idD := idD)
    sρ2 sσ2 hab2 (by simp [hbit_lt idA hA, sσ1, commitBit, hAB, hAD])
    (by simp [hbit_lt idB hB, sσ1, commitBit, hBD]) (by simp [hbit_lt idD hD, sσ1, commitBit])
    fun r hr => by simp [sσ2, (hbit_aux ⟨r, hr⟩ hr).1, (hbit_aux ⟨r, hr⟩ hr).2]
  let sσ3 := deliverComBit (deliverComBit (deliverComBit sσ2 sender idA) sender idB) sender idD
  let sσ4 := updBank sσ3 sender fun bk =>
    { bk with comDelivered :=
        updFlag bk.comDelivered (andRSlot (cap κ) κ idD) (andUSlot (cap κ) κ idD) κ }
  have h4ab : (sσ4.bank sender).aborted = false := by simp [sσ4, sσ3, deliverComBit, hab2]
  have h4cd {id : ℕ} (h : (sσ3.bank sender).comDelivered id = true) :
      (sσ4.bank sender).comDelivered id = true :=
    by simpa [sσ4] using (updFlag_iff ..).mpr (Or.inl h)
  have hcd4Sent : (sσ4.bank sender).comDelivered (extCap cap κ) = false := by
    refine Bool.eq_false_iff.mpr fun hc => ?_
    rcases (updFlag_iff ..).mp (by simpa [sσ4] using hc) with hc3 | ⟨r, hr, hR | hU⟩
    · simp only [sσ3, deliverComBit, sσ2, updBank_self, h2cd] at hc3
      simp [sσ1, commitBit, HCom2State.init, hExt hD, hExt hB, hExt hA] at hc3
    · exact Nat.ne_of_gt (andRSlot_lt hD hr) hR
    · exact Nat.ne_of_gt (andUSlot_lt hD hr) hU
  have hSend := closeEval_real_sendChallenge (cap := cap) (κ := κ) (C := ∅)
    sender idA idB idD sρ2 sσ4
    (by simp only [HComState.stepReceiver, hcd4Sent, h4ab, Bool.false_eq_true, ↓reduceIte])
  have hchk4 : evalCheckAuxCom (sσ4.bank sender) (cap κ) κ idD κ = true :=
    (evalCheckAuxCom_iff ..).mpr fun r hr =>
      ⟨by simpa [sσ4] using (updFlag_iff ..).mpr (Or.inr ⟨r, hr, Or.inl rfl⟩),
       by simpa [sσ4] using (updFlag_iff ..).mpr (Or.inr ⟨r, hr, Or.inr rfl⟩)⟩
  simp only [Finset.notMem_empty, sρ2, sρ1, ComAndHybridState.verifierProof_setProver,
    ComAndHybridState.verifierProof_setBit, ComAndHybridState.proverProof_setProver,
    Function.update_self, ProverProofState.ann?, beq_self_eq_true, hA, hB, hD, decide_true,
    h4ab, Bool.not_false, hchk4, h4cd (id := idA) (by simp [sσ3, deliverComBit, hAD, hAB]),
    h4cd (id := idB) (by simp [sσ3, deliverComBit, hBD]),
    h4cd (id := idD) (by simp [sσ3, deliverComBit]), Bool.and_self, ↓reduceIte] at hSend
  dsimp only [honestAfterProveEnv]
  rw [runWith_pbind hDelivPhase, runWith_qbind_map hSend]
  simp only [pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun es hes => ?_
  rw [eval_sampleBits] at hes
  supp_cases hes with ⟨v, rfl⟩
  have h4b : (sσ4.bank sender).bits = (sσ2.bank sender).bits := by simp [sσ4, sσ3, deliverComBit]
  exact runWith_honest_afterChallenge cap sender a b κ rVec v sρ2 sσ4
    ⟨by simp [sρ2], by simp [sρ2, sρ1, hAB, hAD]⟩
    ⟨by simp [h4b, hbit_lt idA hA, sσ1, commitBit, hAB, hAD],
     by simp [h4b, hbit_lt idB hB, sσ1, commitBit, hBD],
     by simp [h4b, hbit_lt idD hD, sσ1, commitBit],
     fun r => by simp [h4b, sσ2, (hbit_aux r r.isLt).1, (hbit_aux r r.isLt).2]⟩
    h4ab hcd4Sent

/-- Honest-run completeness of `comAndProtocol cap`: under the explicit honest delivery schedule
`comAndHonestEnv cap sender idA idB idD a b` with no corrupted parties (`C = ∅`), for any valid
distinct slots `idA, idB, idD < cap κ` and any bits `a, b : Bool`, verifier `1 - sender` outputs
`some (.andVerified sender idA idB idD)` with probability `1` (`PMF.pure true`). -/
theorem eval_exec_comAndHonestEnv (cap : ℕ → ℕ) (sender : Fin 2) {idA idB idD : ℕ}
    (a b : Bool) (κ : ℕ) (z : List Bool)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hAB : idA ≠ idB) (hAD : idA ≠ idD) (hBD : idB ≠ idD) :
    (exec (comAndProtocol cap) (dummyAdversary 2 _ _) ∅
      (comAndHonestEnv cap sender idA idB idD a b) κ z).eval = PMF.pure true := by
  have h0 : ((corruptRouter ∅ (comAndProtocol cap κ ∅)).run
      (comAndHonestEnv cap sender idA idB idD a b κ z)).eval =
      (ProbOracleComp.runWith (realStep cap κ)
        (comAndHonestEnv cap sender idA idB idD a b κ z)
        ({}, HCom2State.init (extCap cap κ))).map Prod.fst := by
    refine (Machine.eval_run_eq_bind_closeEval _ _).trans ?_
    refine (congrArg (fun m => PMF.bind m _) (realMachine_init_eval cap κ ∅)).trans ?_
    exact (PMF.pure_bind _ _).trans
      (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom _ _ _))
  rw [exec_dummyAdversary, h0]
  have hs0 : sender ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty sender
  have hExt : ∀ {id}, id < cap κ → id < extCap cap κ := fun h => by grind
  set sσ0 := HCom2State.init (extCap cap κ)
  let sρ1 := ((({} : ComAndHybridState).setBit sender idA a).setBit sender idB b).setBit
    sender idD (a && b)
  let sσ1 := commitBit (commitBit (commitBit sσ0 sender idA a) sender idB b) sender idD (a && b)
  have hcA := realStep_commit (cap := cap) (κ := κ) (sender := sender) (sρ := {}) (sσ := sσ0)
    a hA rfl (hExt hA) rfl
  have hcB := realStep_commit (cap := cap) (κ := κ) (sender := sender)
    (sρ := ({} : ComAndHybridState).setBit sender idA a) (sσ := commitBit sσ0 sender idA a)
    b hB (by simp [hAB.symm]) (by simp [commitBit, sσ0, HCom2State.init, hExt hB])
    (by simp [commitBit, sσ0, HCom2State.init, hAB.symm])
  have hcD := realStep_commit (cap := cap) (κ := κ) (sender := sender)
    (sρ := (({} : ComAndHybridState).setBit sender idA a).setBit sender idB b)
    (sσ := commitBit (commitBit sσ0 sender idA a) sender idB b)
    (a && b) hD (by simp [hBD.symm, hAD.symm]) (by simp [commitBit, sσ0, HCom2State.init, hExt hD])
    (by simp [commitBit, sσ0, HCom2State.init, hAD.symm, hBD.symm])
  have hProve := closeEval_real_proveAnd_go (cap := cap) (κ := κ) (idA := idA) (idB := idB)
    (idD := idD) (a := a) (b := b) (sρ := sρ1) (sσ := sσ1) hs0
    (by simp [sρ1]) (by simp [sρ1, hAB, hAD]) (by simp [sρ1, hBD]) (by simp [sρ1])
  dsimp only [comAndHonestEnv]
  rw [runWith_qbind hcA, runWith_qbind hcB, runWith_qbind hcD, runWith_qbind_map hProve]
  simp only [pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rVec _ => ?_
  exact runWith_honest_afterProve cap sender a b κ rVec hA hB hD hAB hAD hBD

end Cslib.Crypto.Protocols.UC
