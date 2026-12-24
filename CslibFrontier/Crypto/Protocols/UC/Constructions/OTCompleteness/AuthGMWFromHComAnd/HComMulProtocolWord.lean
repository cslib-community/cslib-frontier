/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.Hybrid
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.NetPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for `hComMulHybridWord` and `hComMulWordProtocol`

Top-level entry point for the strict-PPT word-state counterpart of `hComMulProtocol cap` (#1212),
re-exporting the binary word ports (`HComMulProtocolWord.Ports`), the lazy-normalizing
multi-session string-OT word-state functionality `fMulOTWord` (`HComMulProtocolWord.MultiOT`), and
the word-state hybrid/composed protocols `hComMulHybridWord`, `hComMulWordIdealSubs`, and
`hComMulWordProtocol` together with their exact UC execution equivalences
`eval_exec_composeHetFamily_hComMulHybridWord_eq` and `eval_exec_hComMulWordProtocol_eq`
(`HComMulProtocolWord.Hybrid`).

Because `hComMulProtocol` composes `hComMulHybrid` via `composeHetFamily` over two heterogeneous
subroutines—session `0` (`fHComAnd (mulExtCap cap)`) and session `1`
(`(fotFixedLen mulOTLen).multiSession MulOTSID`)—this module:

1. Bounds every activation's additive encoded-state growth by
   `128 * (encNat (cap κ)).length + 128 * κ + 256` (independent of `PPTParam.replyBound`, using
   `lookupMulReq_inBounds` and `BitString.length_lowBits`) and combines it with the oracle-PPT
   handler certificates from privately imported `HComMulProtocolWord.NetPPT` to prove
   `hComMulHybridWord_isPPT`.
2. Certifies each word-state ideal subroutine in `hComMulWordIdealSubs_isPPT`, and combines
   `fHComAndWord_exists_linear_cert` and `fMulOTWord_exists_linear_cert` into a single
   linear-growth `PPTCertificate` for the two-session `SSP.parFinDep` router (`K = 384`).
   (Note: `fHComMulWord_exists_linear_cert` in `HComMulWordState` certifies the *ideal target*
   `fHComMulWord` rather than a subroutine of `hComMulProtocol`, so its pattern is mirrored for
   `fHComAndWord` and `fMulOTWord`.)
3. Bounds per-activation `WordInterface.requestCost` of `pkgMultiHybridWrap` on
   `hComMulHybridWord` by a polynomial-time unary budget, and invokes
   `PPTCertificate.hetMultiHybridWrap` with `PPTCertificate.isPPT_comp_of_steady` to prove
   `hComMulWordProtocol_isPPT`.

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulHybridWord_isPPT`: uniform strict-PPT certificate for
  `hComMulHybridWord cap` over `(hcomMulPartyPort, mulNetPort, hcomMulSubPartyPort)`.
* `Cslib.Crypto.Protocols.UC.hComMulWordIdealSubs_isPPT`: uniform strict-PPT certificate for each
  session `j : Fin 2` of `hComMulWordIdealSubs cap`.
* `Cslib.Crypto.Protocols.UC.hComMulWordProtocol_isPPT`: uniform strict-PPT certificate for the
  composed two-session protocol `hComMulWordProtocol cap` over
  `(hcomMulPartyPort, hcomMulCompNetPort)`.

## Scope and guarantees

All certificates hold in this library's two-party, static-corruption, pull-based word-port UC model
(`UC.WordInterface`, `UC.PPT`, `UC.PPT.HetMultiSession`, `UC.PPT.Composition`) whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. Like `HComMulProtocol.lean`,
isolated party-`0` and party-`1` states live inside `hComMulHybridWord` (there is no separate
per-party `Machine` type); per-party handler oracle-PPT certificates are proved in
`HComMulProtocolWord.NetPPT`. `hComMulHybridWord` is not globally `Machine.IsReplyBounded` because
`queryOpen ids` echoes `ids`, and neither `HetMultiHybridProtocol.IsPPT` nor `Protocol.IsPPT`
requires it. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HComMulProtoWordInternal

/-! ### Binary `encNat` length helpers and lowered-support predicate -/

private theorem len_encMulSpec_le {c : ℕ} {sp : MulSpec} (h : sp.inBounds c = true) :
    (encMulSpec sp).length ≤ 7 * (encNat c).length + 3 := by
  obtain ⟨ha, hb, hu, hv⟩ := mulSpec_bounds h
  have h1 := length_encNat_mono ha.le
  have h2 := length_encNat_mono hb.le
  have h3 := length_encNat_mono hu.le
  have h4 := length_encNat_mono hv.le
  enc_len [encMulSpec_apply, h1, h2, h3, h4]

private theorem len_encFin2_le (i : Fin 2) : (encFinEnum (Fin 2) i).length ≤ 1 := by
  fin_cases i <;> decide

private def LowOut {α : Type} (lim : ℕ) (P : α → Prop) (prog : ProbOracleComp MulPartySpec α) :
    Prop :=
  ∀ y ∈ OracleComp.support (mulLow lim prog), P y

private theorem LowOut.pure {α : Type} {lim : ℕ} {P : α → Prop} {a : α} (ha : P a) :
    LowOut lim P (Pure.pure a) := by
  intro y hy
  simp only [mulLow, ProbOracleComp.lowerWith_pure] at hy
  exact OracleComp.eq_of_mem_supportWith_pure hy ▸ ha

private theorem LowOut.bind {α β : Type} {lim : ℕ} {P : β → Prop}
    {m : ProbOracleComp MulPartySpec α} {k : α → ProbOracleComp MulPartySpec β}
    (hk : ∀ a, LowOut lim P (k a)) : LowOut lim P (m >>= k) := by
  intro y hy
  simp only [mulLow, ProbOracleComp.lowerWith_bind] at hy
  obtain ⟨a, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  exact hk a y hy'

private theorem LowOut.bind_uniformBits {β : Type} {lim n : ℕ} {P : β → Prop}
    {k : List Bool → ProbOracleComp MulPartySpec β}
    (hk : ∀ bs, bs.length = n → LowOut lim P (k bs)) :
    LowOut lim P (ProbOracleComp.sample (uniformBits n) >>= k) := by
  intro y hy
  simp only [mulLow, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] at hy
  obtain ⟨bs, hbs, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  rw [uniformBits, ProbOracleComp.sample_map] at hbs
  obtain ⟨r, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hbs
  exact hk _ (BitString.length_lowBits n r.val) y hy'

/-! ### Steady encoded-state growth bounds for `hComMulHybridWord` -/

private def mulHalfGrowth (c κ : ℕ) : ℕ := 64 * (encNat c).length + 64 * κ + 128

private def mulStateGrowth (c κ : ℕ) : ℕ := 128 * (encNat c).length + 128 * κ + 256

private def StateFits (c κ : ℕ) (s s' : HComMulHybridWordState) : Prop :=
  (encHComMulHybridWordState s').length ≤
    (encHComMulHybridWordState s).length + mulStateGrowth c κ

private theorem stateFits_self (c κ : ℕ) (s : HComMulHybridWordState) : StateFits c κ s s :=
  Nat.le_add_right _ _

private theorem stateFits_p0 {c κ : ℕ} (s : HComMulHybridWordState) {p0' : MulP0WordState}
    (h : (encMulP0WordState p0').length ≤ (encMulP0WordState s.p0).length + mulHalfGrowth c κ) :
    StateFits c κ s { s with p0 := p0' } := by
  dsimp only [StateFits, mulStateGrowth]
  dsimp only [mulHalfGrowth] at h
  enc_len [encHComMulHybridWordState_apply, h]

private theorem stateFits_p1 {c κ : ℕ} (s : HComMulHybridWordState) {p1' : MulP1WordState}
    (h : (encMulP1WordState p1').length ≤ (encMulP1WordState s.p1).length + mulHalfGrowth c κ) :
    StateFits c κ s { s with p1 := p1' } := by
  dsimp only [StateFits, mulStateGrowth]
  dsimp only [mulHalfGrowth] at h
  enc_len [encHComMulHybridWordState_apply, h]

private theorem stateFits_p0_abort {c κ mId : ℕ} (s : HComMulHybridWordState)
    (hm : (encNat mId).length ≤ (encNat c).length) :
    StateFits c κ s { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } } :=
  stateFits_p0 s (by dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm])

private theorem stateFits_p1_abort {c κ mId : ℕ} (s : HComMulHybridWordState)
    (hm : (encNat mId).length ≤ (encNat c).length) :
    StateFits c κ s { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } } :=
  stateFits_p1 s (by dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm])

private theorem lowOut_partyHandle_grow (lim c κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : HComMulInput) (s : HComMulHybridWordState) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulPartyHandleWord c C i x s) := by
  dsimp only [hComMulPartyHandleWord]
  by_cases hiC : i ∈ C
  · simp only [hiC, ↓reduceIte]
    exact LowOut.pure (stateFits_self c κ s)
  simp only [hiC, ↓reduceIte]
  cases x with
  | commit id b =>
    dsimp only
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      split_ifs with hcond
      · have hid := length_encNat_mono
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1).le
        exact LowOut.bind fun _ => LowOut.pure (stateFits_p0 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hid]))
      · exact LowOut.pure (stateFits_self c κ s)
    · simp only [hi0, ↓reduceIte]
      split_ifs with hcond
      · have hid := length_encNat_mono
          (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1).le
        exact LowOut.bind fun _ => LowOut.pure (stateFits_p1 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hid]))
      · exact LowOut.pure (stateFits_self c κ s)
  | reqMul mId sp =>
    dsimp only
    split_ifs with hcond _ _ _
    · obtain ⟨hm, hsp⟩ := (Bool.and_eq_true _ _).mp hcond
      have hm' := length_encNat_mono (of_decide_eq_true hm).le
      have hsp' := len_encMulSpec_le hsp
      exact LowOut.pure (stateFits_p0 s (by
        dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm', hsp']))
    · exact LowOut.pure (stateFits_self c κ s)
    · obtain ⟨hm, hsp⟩ := (Bool.and_eq_true _ _).mp hcond
      have hm' := length_encNat_mono (of_decide_eq_true hm).le
      have hsp' := len_encMulSpec_le hsp
      exact LowOut.pure (stateFits_p1 s (by
        dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm', hsp']))
    · exact LowOut.pure (stateFits_self c κ s)
    · exact LowOut.pure (stateFits_self c κ s)
  | _ =>
    dsimp only
    repeat' (first
      | exact LowOut.pure (stateFits_self c κ s)
      | refine LowOut.bind fun _ => ?_
      | split)

private theorem len_j_le_kappa {κ j : ℕ} (hj : j < mulCheckReps κ) : (encNat j).length ≤ κ :=
  (length_encNat_le_self j).trans (by dsimp only [mulCheckReps] at hj; omega)

private theorem lowOut_beaver_commit {lim c κ : ℕ} (s : HComMulHybridWordState)
    (party : Fin 2) (qOpen : HComAndInput) (c1 c2 : Bool → HComAndInput)
    (stOk : Bool → HComMulHybridWordState) (stAb : HComMulHybridWordState)
    (hok : ∀ b, StateFits c κ s (stOk b)) (hab : StateFits c κ s stAb) :
    LowOut lim (fun r : MulNetR × HComMulHybridWordState => StateFits c κ s r.2) (do
      let o ← qHComAnd party qOpen
      match o with
      | some (.openedLin _ b) =>
        let _ ← qHComAnd party (c1 b)
        let _ ← qHComAnd party (c2 b)
        pure (.ack, stOk b)
      | some .aborted => pure (.ack, stAb)
      | _ => pure (.ack, s)) := by
  refine LowOut.bind fun o => ?_
  rcases o with _ | (_ | ⟨_, b⟩ | _ | _)
  · exact LowOut.pure (stateFits_self c κ s)
  · exact LowOut.pure (stateFits_self c κ s)
  · exact LowOut.bind fun _ => LowOut.bind fun _ => LowOut.pure (hok b)
  · exact LowOut.pure (stateFits_self c κ s)
  · exact LowOut.pure hab

private theorem lowOut_netP0_ot_grow (lim c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ => True
      | _ => False) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP0Word c κ ∅ q s) := by
  have hK : mulCheckReps κ = κ + 1 := rfl
  have hL : mulOTLen κ = 2 * (κ + 1) + 1 := rfl
  cases q with
  | initR mId =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetInitRWord]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      exact LowOut.bind fun _ => LowOut.bind fun _ => LowOut.pure (stateFits_p0 s (by
        dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm]))
    · exact LowOut.pure (stateFits_self c κ s)
  | startOT0 mId j =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetStartOT0Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      have hj := len_j_le_kappa h.1.1.2
      cases lookupMulReq c s.p0.req mId <;> cases s.p0.rBit.lookup mId
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      exact LowOut.bind_uniformBits fun rM hr => LowOut.bind_uniformBits fun uM hu =>
        LowOut.bind fun _ => LowOut.bind fun _ => LowOut.bind fun _ =>
          LowOut.pure (stateFits_p0 s (by
            dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm, hj, hr, hu, hK, hL]))
    · exact LowOut.pure (stateFits_self c κ s)
  | respondChal1 mId j es =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetRespondChal1Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.1.1.le
      have hj := len_j_le_kappa h.1.1.1.1.2
      exact LowOut.bind fun _ => LowOut.pure (stateFits_p0 s (by
        dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm, hj]))
    · exact LowOut.pure (stateFits_self c κ s)
  | _ => exact hq.elim

private theorem lowOut_netP0_chal_grow (lim c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .sendChal2 _ _ | .verifyChal2 _ _ => True
      | _ => False) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP0Word c κ ∅ q s) := by
  have hK : mulCheckReps κ = κ + 1 := rfl
  cases q with
  | sendChal2 mId j =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetSendChal2Word]
    cases s.p0.chal2.lookup (mId, j) with
    | some _ =>
      dsimp only
      split_ifs <;> exact LowOut.pure (stateFits_self c κ s)
    | none =>
      dsimp only
      split_ifs with h <;> try exact LowOut.pure (stateFits_self c κ s)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.le
      have hj := len_j_le_kappa h.1.2
      refine LowOut.bind fun _ => LowOut.bind fun _ => ?_
      split_ifs
      · exact LowOut.bind_uniformBits fun es hes => LowOut.bind fun _ =>
          LowOut.pure (stateFits_p0 s (by
            dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm, hj, hes, hK]))
      · exact LowOut.pure (stateFits_self c κ s)
  | verifyChal2 mId j =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetVerifyChal2Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      have hj := len_j_le_kappa h.1.1.2
      cases s.p0.rBit.lookup mId <;> cases s.p0.otData.lookup (mId, j) <;>
        cases s.p0.chal2.lookup (mId, j)
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      refine LowOut.bind fun r => ?_
      cases r with
      | waiting => exact LowOut.pure (stateFits_self c κ s)
      | passed _ | failed => exact LowOut.pure (stateFits_p0 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm, hj]))
    · exact LowOut.pure (stateFits_self c κ s)
  | _ => exact hq.elim

private theorem lowOut_netP0_late_grow (lim c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ | .sendChal2 _ _ | .verifyChal2 _ _ => False
      | _ => True) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP0Word c κ ∅ q s) := by
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _ => exact hq.elim
  | openD mId =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetOpenDWord]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      cases lookupMulReq c s.p0.req mId <;> cases s.p0.rBit.lookup mId
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      rename_i sp _
      dsimp only
      cases s.p0.bits.lookup sp.idA
      · exact LowOut.pure (stateFits_self c κ s)
      · exact LowOut.bind fun _ => LowOut.pure (stateFits_p0 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm]))
    · exact LowOut.pure (stateFits_self c κ s)
  | commitU mId =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetCommitUWord]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.le
      cases hreq : lookupMulReq c s.p0.req mId <;> cases s.p0.rBit.lookup mId <;>
        cases s.p0.beaverD.lookup mId
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      rename_i sp _ _
      have hu := length_encNat_mono (mulSpec_bounds (lookupMulReq_inBounds hreq)).2.2.1.le
      dsimp only; split_ifs
      · exact lowOut_beaver_commit s 0 _ _ _ _ _
          (fun _ => stateFits_p0 s (by
            dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm, hu]))
          (stateFits_p0_abort s hm)
      · exact LowOut.pure (stateFits_self c κ s)
    · exact LowOut.pure (stateFits_self c κ s)
  | finish0 mId =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetFinish0Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.le
      cases lookupMulReq c s.p0.req mId <;> cases s.p0.beaverD.lookup mId <;>
        cases s.p0.beaverU.lookup mId
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      refine LowOut.bind fun ov => ?_
      rcases ov with _ | (_ | ⟨_, _ | _⟩ | _ | _)
      all_goals first
        | exact LowOut.pure (stateFits_self c κ s)
        | exact LowOut.pure (stateFits_p0 s (by
            dsimp only [mulHalfGrowth]; enc_len [encMulP0WordState_apply, hm]))
    · exact LowOut.pure (stateFits_self c κ s)
  | abortParty mId _ =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte, mulNetAbort0Word]
    split_ifs with h
    · have hm := length_encNat_mono (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1).le
      exact LowOut.pure (stateFits_p0_abort s hm)
    · exact LowOut.pure (stateFits_self c κ s)
  | _ =>
    simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte]
    exact LowOut.pure (stateFits_self c κ s)

private theorem lowOut_netP1_ot_grow (lim c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ => True
      | _ => False) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP1Word c κ ∅ q s) := by
  have hL : mulOTLen κ = 2 * (κ + 1) + 1 := rfl
  cases q with
  | startOT1 mId j =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetStartOT1Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      have hj := len_j_le_kappa h.1.1.2
      cases lookupMulReq c s.p1.req mId
      · exact LowOut.pure (stateFits_self c κ s)
      · exact LowOut.bind fun _ => LowOut.bind fun _ => LowOut.pure (stateFits_p1 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hj]))
    · exact LowOut.pure (stateFits_self c κ s)
  | commitOT1 mId j =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetCommitOT1Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      have hj := len_j_le_kappa h.1.1.2
      cases lookupMulReq c s.p1.req mId <;> cases s.p1.choice.lookup (mId, j)
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      refine LowOut.bind fun out => ?_
      rcases out with _ | (vs | _)
      · exact LowOut.pure (stateFits_self c κ s)
      · dsimp only; split_ifs with hvs
        · exact LowOut.bind fun _ => LowOut.bind fun _ => LowOut.pure (stateFits_p1 s (by
            dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hj, hvs, hL]))
        · exact LowOut.pure (stateFits_self c κ s)
      · exact LowOut.pure (stateFits_p1_abort s hm)
    · exact LowOut.pure (stateFits_self c κ s)
  | check0Com mId j =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetCheck0ComWord]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.1.le
      have hj := len_j_le_kappa h.1.1.1.2
      refine LowOut.bind fun _ => LowOut.bind fun _ => LowOut.bind fun _ => ?_
      split_ifs
      · exact LowOut.pure (stateFits_p1 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hj]))
      · exact LowOut.pure (stateFits_self c κ s)
    · exact LowOut.pure (stateFits_self c κ s)
  | _ => exact hq.elim

private theorem lowOut_netP1_chal_grow (lim c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .sendChal1 _ _ | .verifyChal1 _ _ | .respondChal2 _ _ _ => True
      | _ => False) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP1Word c κ ∅ q s) := by
  have hK : mulCheckReps κ = κ + 1 := rfl
  cases q with
  | sendChal1 mId j =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetSendChal1Word]
    cases s.p1.chal1.lookup (mId, j) with
    | some _ =>
      dsimp only
      split_ifs <;> exact LowOut.pure (stateFits_self c κ s)
    | none =>
      dsimp only
      split_ifs with h <;> try exact LowOut.pure (stateFits_self c κ s)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.le
      have hj := len_j_le_kappa h.1.2
      exact LowOut.bind_uniformBits fun es hes => LowOut.pure (stateFits_p1 s (by
        dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hj, hes, hK]))
  | verifyChal1 mId j =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetVerifyChal1Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      have hj := len_j_le_kappa h.1.1.2
      cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
        cases s.p1.chal1.lookup (mId, j)
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      refine LowOut.bind fun r => ?_
      cases r with
      | waiting => exact LowOut.pure (stateFits_self c κ s)
      | passed _ | failed => exact LowOut.pure (stateFits_p1 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hj]))
    · exact LowOut.pure (stateFits_self c κ s)
  | respondChal2 mId j es =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetRespondChal2Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.1.1.le
      have hj := len_j_le_kappa h.1.1.1.1.2
      cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j)
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      refine LowOut.bind fun r => ?_
      cases r with
      | waiting => exact LowOut.pure (stateFits_self c κ s)
      | passed _ => exact LowOut.bind fun _ => LowOut.pure (stateFits_p1 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hj]))
      | failed => exact LowOut.pure (stateFits_p1 s (by
          dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hj]))
    · exact LowOut.pure (stateFits_self c κ s)
  | _ => exact hq.elim

private theorem lowOut_finish1_reply {lim c κ : ℕ} (s sOk sAb : HComMulHybridWordState)
    (od ou : Option HComAndOutput) (e : Bool)
    (hok : StateFits c κ s sOk) (hab : StateFits c κ s sAb) :
    LowOut lim (fun r : MulNetR × HComMulHybridWordState => StateFits c κ s r.2)
      (match od, ou with
      | some (.openedLin _ d), some (.openedLin _ w) =>
        if w == (d && e) then pure (.ack, sOk) else pure (.ack, sAb)
      | some .aborted, _ | _, some .aborted => pure (.ack, sAb)
      | _, _ => pure (.ack, s)) := by
  rcases od with _ | o1 <;> rcases ou with _ | o2
  · exact LowOut.pure (stateFits_self c κ s)
  · cases o2 with | aborted => exact LowOut.pure hab | _ => exact LowOut.pure (stateFits_self c κ s)
  · cases o1 with | aborted => exact LowOut.pure hab | _ => exact LowOut.pure (stateFits_self c κ s)
  · cases o1 with
    | aborted => exact LowOut.pure hab
    | openedLin _ _ =>
      cases o2 with
      | openedLin _ _ =>
        dsimp only
        split_ifs
        · exact LowOut.pure hok
        · exact LowOut.pure hab
      | aborted => exact LowOut.pure hab
      | _ => exact LowOut.pure (stateFits_self c κ s)
    | _ =>
      cases o2 with
      | aborted => exact LowOut.pure hab
      | _ => exact LowOut.pure (stateFits_self c κ s)

private theorem lowOut_netP1_late_grow (lim c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ | .sendChal1 _ _
      | .verifyChal1 _ _ | .respondChal2 _ _ _ => False
      | _ => True) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP1Word c κ ∅ q s) := by
  cases q with
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _
  | verifyChal1 _ _ | respondChal2 _ _ _ => exact hq.elim
  | openE mId =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetOpenEWord]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.1.le
      cases lookupMulReq c s.p1.req mId with
      | none => exact LowOut.pure (stateFits_self c κ s)
      | some sp =>
        dsimp only
        cases s.p1.bits.lookup sp.idB
        · exact LowOut.pure (stateFits_self c κ s)
        · exact LowOut.bind fun _ => LowOut.pure (stateFits_p1 s (by
            dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm]))
    · exact LowOut.pure (stateFits_self c κ s)
  | commitV mId =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetCommitVWord]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.le
      cases hreq : lookupMulReq c s.p1.req mId <;> cases s.p1.beaverE.lookup mId
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      rename_i sp _
      have hv := length_encNat_mono (mulSpec_bounds (lookupMulReq_inBounds hreq)).2.2.2.le
      dsimp only; split_ifs
      · exact lowOut_beaver_commit s 1 _ _ _ _ _
          (fun _ => stateFits_p1 s (by
            dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm, hv]))
          (stateFits_p1_abort s hm)
      · exact LowOut.pure (stateFits_self c κ s)
    · exact LowOut.pure (stateFits_self c κ s)
  | finish1 mId =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetFinish1Word]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hm := length_encNat_mono h.1.1.le
      cases lookupMulReq c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;>
        cases s.p1.beaverV.lookup mId
      all_goals try exact LowOut.pure (stateFits_self c κ s)
      rename_i _ _ v
      have hout : StateFits c κ s
          { s with p1 := { s.p1 with outShare := (mId, v) :: s.p1.outShare } } :=
        stateFits_p1 s (by dsimp only [mulHalfGrowth]; enc_len [encMulP1WordState_apply, hm])
      exact LowOut.bind fun od => LowOut.bind fun ou =>
        lowOut_finish1_reply s _ _ od ou _ hout (stateFits_p1_abort s hm)
    · exact LowOut.pure (stateFits_self c κ s)
  | abortParty mId _ =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte, mulNetAbort1Word]
    split_ifs with h
    · have hm := length_encNat_mono (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1).le
      exact LowOut.pure (stateFits_p1_abort s hm)
    · exact LowOut.pure (stateFits_self c κ s)
  | _ =>
    simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte]
    exact LowOut.pure (stateFits_self c κ s)

private theorem lowOut_netHandle_grow (lim c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetHandleWord c κ C q s) := by
  have hp0 : ∀ q', LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP0Word c κ C q' s) := by
    intro q'
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [hComMulNetP0Word, h0, ↓reduceIte]
      cases q' <;> exact LowOut.pure (stateFits_self c κ s)
    · rw [show hComMulNetP0Word c κ C q' s = hComMulNetP0Word c κ ∅ q' s by
        simp [hComMulNetP0Word, h0]]
      cases q' with
      | initR _ | startOT0 _ _ | respondChal1 _ _ _ =>
        exact lowOut_netP0_ot_grow lim c κ s _ trivial
      | sendChal2 _ _ | verifyChal2 _ _ =>
        exact lowOut_netP0_chal_grow lim c κ s _ trivial
      | _ => exact lowOut_netP0_late_grow lim c κ s _ trivial
  have hp1 : ∀ q', LowOut lim (fun r => StateFits c κ s r.2) (hComMulNetP1Word c κ C q' s) := by
    intro q'
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [hComMulNetP1Word, h1, ↓reduceIte]
      cases q' <;> exact LowOut.pure (stateFits_self c κ s)
    · rw [show hComMulNetP1Word c κ C q' s = hComMulNetP1Word c κ ∅ q' s by
        simp [hComMulNetP1Word, h1]]
      cases q' with
      | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ =>
        exact lowOut_netP1_ot_grow lim c κ s _ trivial
      | sendChal1 _ _ | verifyChal1 _ _ | respondChal2 _ _ _ =>
        exact lowOut_netP1_chal_grow lim c κ s _ trivial
      | _ => exact lowOut_netP1_late_grow lim c κ s _ trivial
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
  | openD _ | commitU _ | finish0 _ =>
    dsimp only [hComMulNetHandleWord]
    exact hp0 _
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
  | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
    dsimp only [hComMulNetHandleWord]
    exact hp1 _
  | abortParty mId p =>
    fin_cases p
    · exact hp0 (.abortParty mId 0)
    · exact hp1 (.abortParty mId 1)

/-! ### `PPTCertificate` and `IsPPT` for `hComMulHybridWord` and `hComMulWordIdealSubs` -/

private theorem call_to_handler (ch : Type) [Finite ch] :
    ComputableInPolyTime
      (fun c : WordCodec.Call 2 ch =>
        (c.param, (c.request.channel, c.request.payload), c.stateWord))
      (WordCodec.callEnc (ch := ch) 2)
      (encHandlerCall (encPPTParam 2) (encFinite ch) encBits) :=
  .of_eq fun _ => rfl

private theorem call_param_pt (ch : Type) [Finite ch] :
    ComputableInPolyTime WordCodec.Call.param (WordCodec.callEnc (ch := ch) 2) (encPPTParam 2) :=
  (ComputableInPolyTime.fst _ _).comp (call_to_handler ch)

private theorem call_ch_pt (ch : Type) [Finite ch] :
    ComputableInPolyTime (fun c : WordCodec.Call 2 ch => c.request.channel)
      (WordCodec.callEnc (ch := ch) 2) (encFinite ch) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (call_to_handler ch)))

private theorem call_pay_pt (ch : Type) [Finite ch] :
    ComputableInPolyTime (fun c : WordCodec.Call 2 ch => c.request.payload)
      (WordCodec.callEnc (ch := ch) 2) encBits :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (call_to_handler ch)))

private theorem call_sw_pt (ch : Type) [Finite ch] :
    ComputableInPolyTime WordCodec.Call.stateWord (WordCodec.callEnc (ch := ch) 2) encBits :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (call_to_handler ch))

private theorem hComMulHybridWord_handle_oppt {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.protocol hcomMulPartyPort mulNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (hComMulHybridWord cap) mulPartyIface
        (WordInterface.protocol hcomMulPartyPort mulNetPort)
        (fun _ _ => WordCodec.ofDecoder hcomMulHybridWordStateDecoder) x.1 x.2.1 x.2.2) := by
  let iE := WordInterface.protocol hcomMulPartyPort mulNetPort
  let eC := WordCodec.callEnc (ch := iE.Channel) 2
  have hpd := hcomMulPartyPort.queryDecoder.computableInPolyTime
  have hnd := mulNetPort.queryDecoder.computableInPolyTime
  have hsd := hcomMulHybridWordStateDecoder.computableInPolyTime
  have hencS : ComputableInPolyTime encHComMulHybridWordState encHComMulHybridWordState encBits :=
    .of_eq fun _ => rfl
  have hInl : IsOraclePPTOn eC (encProd encBits encBits) fun call =>
      (fun res => (hcomMulPartyPort.reply res.1, encHComMulHybridWordState res.2)) <$>
        mulLow call.param.replyBound
          (let q := hcomMulPartyPort.queryDecoder.decode call.request.payload
           hComMulPartyHandleWord (cap call.param.secParam) call.param.corrupted q.1 q.2
             (hcomMulHybridWordStateDecoder.decode call.stateWord)) :=
    ((oppt_hComMulPartyHandleWord hcap).preprocess (input := eC)
      (((call_param_pt iE.Channel).prod (hsd.comp (call_sw_pt iE.Channel))).prod
        (hpd.comp (call_pay_pt iE.Channel)))).map
      (((ComputableInPolyTime.of_eq fun _ => rfl :
          ComputableInPolyTime hcomMulPartyPort.reply hcomMulPartyPort.reply encBits).comp
        (.fst _ _)).prod (hencS.comp (.snd _ _)))
  have hInr : IsOraclePPTOn eC (encProd encBits encBits) fun call =>
      (fun res => (mulNetPort.reply res.1, encHComMulHybridWordState res.2)) <$>
        mulLow call.param.replyBound
          (hComMulNetHandleWord (cap call.param.secParam) call.param.secParam call.param.corrupted
            (mulNetPort.queryDecoder.decode call.request.payload)
            (hcomMulHybridWordStateDecoder.decode call.stateWord)) :=
    ((oppt_hComMulNetHandleWord hcap).preprocess (input := eC)
      (((call_param_pt iE.Channel).prod (hsd.comp (call_sw_pt iE.Channel))).prod
        (hnd.comp (call_pay_pt iE.Channel)))).map
      (((ComputableInPolyTime.of_eq fun _ => rfl :
          ComputableInPolyTime mulNetPort.reply mulNetPort.reply encBits).comp
        (.fst _ _)).prod (hencS.comp (.snd _ _)))
  have hcall := IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun call : WordCodec.Call 2 iE.Channel => call.request.channel)
    (branch := fun ch call => match ch with
      | .inl () =>
        (fun res => (hcomMulPartyPort.reply res.1, encHComMulHybridWordState res.2)) <$>
          mulLow call.param.replyBound
            (let q := hcomMulPartyPort.queryDecoder.decode call.request.payload
             hComMulPartyHandleWord (cap call.param.secParam) call.param.corrupted q.1 q.2
               (hcomMulHybridWordStateDecoder.decode call.stateWord))
      | .inr () =>
        (fun res => (mulNetPort.reply res.1, encHComMulHybridWordState res.2)) <$>
          mulLow call.param.replyBound
            (hComMulNetHandleWord (cap call.param.secParam) call.param.secParam call.param.corrupted
              (mulNetPort.queryDecoder.decode call.request.payload)
              (hcomMulHybridWordStateDecoder.decode call.stateWord)))
    (call_ch_pt iE.Channel) fun ch => by rcases ch with ⟨⟩ | ⟨⟩; exacts [hInl, hInr]
  refine (hcall.preprocess (WordCodec.callEnc_of_handler 2)).congr
    fun ⟨p, ⟨ch, w⟩, sw⟩ _ _ _ => ?_
  rcases ch with ⟨⟩ | ⟨⟩ <;> rfl

private theorem hComMulHybridWordCert_init (cap : ℕ → ℕ) :
    IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
      (WordCodec.ofDecoder hcomMulHybridWordStateDecoder).enc <$>
        (hComMulHybridWord cap p.secParam p.corrupted).init) := by
  have hinit : ComputableInPolyTime (fun _ : PPTParam 2 => ({} : HComMulHybridWordState))
      (encPPTParam 2) encHComMulHybridWordState := .const ({} : HComMulHybridWordState)
  exact (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
    dsimp only [hComMulHybridWord, WordCodec.ofDecoder]

private theorem hComMulHybridWordCert_growth_poly {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PolyBounded (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => mulStateGrowth (cap pair.1.secParam) pair.1.secParam) := by
  have hκ : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by realize_ppt
  have hc := (hcap.comp hκ).polyBounded_length
  have hκb : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => pair.1.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using hκ.polyBounded_length
  exact (((PolyBounded.const 128).mul hc).add ((PolyBounded.const 128).mul hκb)).add (.const 256)

private theorem hComMulHybridWordCert_preserve (cap : ℕ → ℕ) (p : PPTParam 2)
    (req : (WordInterface.protocol hcomMulPartyPort mulNetPort).Channel × List Bool)
    (s : HComMulHybridWordState) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (hComMulHybridWord cap) mulPartyIface
      (WordInterface.protocol hcomMulPartyPort mulNetPort)
      (fun _ _ => WordCodec.ofDecoder hcomMulHybridWordStateDecoder) p req
      ((WordCodec.ofDecoder hcomMulHybridWordStateDecoder).enc s))) :
    res.2.length ≤
      ((WordCodec.ofDecoder hcomMulHybridWordStateDecoder).enc s).length +
        mulStateGrowth (cap p.secParam) p.secParam := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · dsimp only [wordHandle, WordCodec.ofDecoder, hComMulHybridWord, StateT.run,
      WordInterface.protocol, WordInterface.sum, WordInterface.net] at s hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hg : StateFits (cap p.secParam) p.secParam
        (hcomMulHybridWordStateDecoder.decode (encHComMulHybridWordState s)) y.2 :=
      lowOut_partyHandle_grow p.replyBound (cap p.secParam) p.secParam p.corrupted _ _ _ y hy
    rw [hcomMulHybridWordStateDecoder.decode_enc s] at hg
    exact hg
  · dsimp only [wordHandle, WordCodec.ofDecoder, hComMulHybridWord, StateT.run,
      WordInterface.protocol, WordInterface.sum, WordInterface.net] at s hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hg : StateFits (cap p.secParam) p.secParam
        (hcomMulHybridWordStateDecoder.decode (encHComMulHybridWordState s)) y.2 :=
      lowOut_netHandle_grow p.replyBound (cap p.secParam) p.secParam p.corrupted _ _ y hy
    rw [hcomMulHybridWordStateDecoder.decode_enc s] at hg
    exact hg

private noncomputable def hComMulHybridWordCert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (hComMulHybridWord cap) mulPartyIface
      (WordInterface.protocol hcomMulPartyPort mulNetPort) where
  codec _ _ := WordCodec.ofDecoder hcomMulHybridWordStateDecoder
  init := hComMulHybridWordCert_init cap
  handle := hComMulHybridWord_handle_oppt hcap
  normalize := WordCodec.computable_normalize_ofDecoder hcomMulHybridWordStateDecoder
  growth p _ := mulStateGrowth (cap p.secParam) p.secParam
  growth_poly := hComMulHybridWordCert_growth_poly hcap
  preserve := hComMulHybridWordCert_preserve cap

/-- In the two-party word-port UC model over `(hcomMulPartyPort, mulNetPort, hcomMulSubPartyPort)`,
`hComMulHybridWord cap` is uniform strict PPT whenever `cap` is computable in polynomial time from
unary `κ` to binary `encNat`. -/
theorem hComMulHybridWord_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulHybridWord cap).IsPPT hcomMulPartyPort mulNetPort hcomMulSubPartyPort :=
  ⟨hComMulHybridWordCert hcap⟩

/-- Each word-state ideal subroutine in `hComMulWordIdealSubs cap` (`fHComAndWord (mulExtCap cap)`
on session `0`, `fMulOTWord mulOTLen` on session `1`) is uniform strict PPT whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem hComMulWordIdealSubs_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (j : Fin 2) :
    (hComMulWordIdealSubs cap j).IsPPT (hcomMulSubPartyPort j) (hcomMulSubBackPort j) := by
  fin_cases j
  · obtain ⟨c0⟩ := fHComAndWord_isPPT (computable_mulExtCap hcap)
    exact ⟨c0.toProtocol⟩
  · obtain ⟨c1⟩ := fMulOTWord_isPPT (computable_mulOTLen_unary .id')
    exact ⟨c1.toProtocol⟩

/-! ### Two-session `SSP.parFinDep` `PPTCertificate` with linear growth -/

private def fin2PiCodec {S : Fin 2 → Type} (c0 : WordCodec (S 0)) (c1 : WordCodec (S 1)) :
    WordCodec ((j : Fin 2) → S j) where
  enc :=
    ⟨fun s => encProd c0.enc c1.enc (s 0, s 1), fun s t h => by
      obtain ⟨h0, h1⟩ := Prod.mk.inj ((encProd c0.enc c1.enc).injective h)
      funext j
      fin_cases j
      · exact h0
      · exact h1⟩
  decode w := fun
    | 0 => c0.decode (undelimit w)
    | 1 => c1.decode (dropDelimited w)
  decode_enc s := by
    funext j
    fin_cases j <;>
      simp [encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append,
        c0.decode_enc, c1.decode_enc]

private theorem fin2PiCodec_enc_update_zero {S : Fin 2 → Type}
    (c0 : WordCodec (S 0)) (c1 : WordCodec (S 1)) (s : (j : Fin 2) → S j) (v : S 0) :
    (fin2PiCodec c0 c1).enc (Function.update s 0 v) = encProd c0.enc c1.enc (v, s 1) := by
  change encProd c0.enc c1.enc (Function.update s 0 v 0, Function.update s 0 v 1) = _
  rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

private theorem fin2PiCodec_enc_update_one {S : Fin 2 → Type}
    (c0 : WordCodec (S 0)) (c1 : WordCodec (S 1)) (s : (j : Fin 2) → S j) (v : S 1) :
    (fin2PiCodec c0 c1).enc (Function.update s 1 v) = encProd c0.enc c1.enc (s 0, v) := by
  change encProd c0.enc c1.enc (Function.update s 1 v 0, Function.update s 1 v 1) = _
  rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]

private theorem fin2PiCodec_len_zero {S : Fin 2 → Type}
    (c0 : WordCodec (S 0)) (c1 : WordCodec (S 1)) (s : (j : Fin 2) → S j) (v : S 0)
    {k : ℕ} (hv : (c0.enc v).length ≤ (c0.enc (s 0)).length + k) :
    (c0.enc (s 0)).length ≤ ((fin2PiCodec c0 c1).enc s).length ∧
      ((fin2PiCodec c0 c1).enc (Function.update s 0 v)).length ≤
        ((fin2PiCodec c0 c1).enc s).length + 2 * k := by
  rw [fin2PiCodec_enc_update_zero]
  change (c0.enc (s 0)).length ≤ (encProd c0.enc c1.enc (s 0, s 1)).length ∧
    (encProd c0.enc c1.enc (v, s 1)).length ≤ (encProd c0.enc c1.enc (s 0, s 1)).length + 2 * k
  constructor <;> enc_len [hv]

private theorem fin2PiCodec_len_one {S : Fin 2 → Type}
    (c0 : WordCodec (S 0)) (c1 : WordCodec (S 1)) (s : (j : Fin 2) → S j) (v : S 1)
    {k : ℕ} (hv : (c1.enc v).length ≤ (c1.enc (s 1)).length + k) :
    (c1.enc (s 1)).length ≤ ((fin2PiCodec c0 c1).enc s).length ∧
      ((fin2PiCodec c0 c1).enc (Function.update s 1 v)).length ≤
        ((fin2PiCodec c0 c1).enc s).length + k := by
  rw [fin2PiCodec_enc_update_one]
  change (c1.enc (s 1)).length ≤ (encProd c0.enc c1.enc (s 0, s 1)).length ∧
    (encProd c0.enc c1.enc (s 0, v)).length ≤ (encProd c0.enc c1.enc (s 0, s 1)).length + k
  constructor <;> enc_len [hv]

private theorem parFin2_handle_oppt {ι : Fin 2 → Type} {E : (j : Fin 2) → ι j → Type}
    {M : (j : Fin 2) → ℕ → Finset (Fin 2) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin 2) → WordInterface (E j)}
    (d0 : PPTCertificate (M 0) WordInterface.empty (iE 0))
    (d1 : PPTCertificate (M 1) WordInterface.empty (iE 1)) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (SSP.depSessionInterface iE).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => SSP.parFinDep fun j => M j κ C)
        WordInterface.empty (SSP.depSessionInterface iE)
        (fun κ C => fin2PiCodec (d0.codec κ C) (d1.codec κ C)) x.1 x.2.1 x.2.2) := by
  let iOut := SSP.depSessionInterface iE
  let eC := WordCodec.callEnc (ch := iOut.Channel) 2
  let branch : iOut.Channel → WordCodec.Call 2 iOut.Channel →
      FunctionOracleComp Empty (List Bool × List Bool)
    | ⟨0, c0⟩ => fun call =>
      (fun res => (res.1, encProd encBits encBits
        (res.2, (d1.codec call.param.secParam call.param.corrupted).enc
          ((d1.codec call.param.secParam call.param.corrupted).decode
            (dropDelimited call.stateWord))))) <$>
        wordHandle (M 0) WordInterface.empty (iE 0) d0.codec call.param
          (c0, call.request.payload) (undelimit call.stateWord)
    | ⟨1, c1⟩ => fun call =>
      (fun res => (res.1, encProd encBits encBits
        ((d0.codec call.param.secParam call.param.corrupted).enc
          ((d0.codec call.param.secParam call.param.corrupted).decode
            (undelimit call.stateWord)), res.2))) <$>
        wordHandle (M 1) WordInterface.empty (iE 1) d1.codec call.param
          (c1, call.request.payload) (dropDelimited call.stateWord)
  have hpar := call_param_pt iOut.Channel
  have hpay := call_pay_pt iOut.Channel
  have hsw := call_sw_pt iOut.Channel
  have hund : ComputableInPolyTime undelimit encBits encBits := by realize_ppt
  have hdrp : ComputableInPolyTime dropDelimited encBits encBits := by realize_ppt
  have hencP : ComputableInPolyTime (encProd encBits encBits) (encProd encBits encBits) encBits :=
    .of_eq fun _ => rfl
  let fC := ComputableInPolyTime.fst eC (encProd encBits encBits)
  let fR := ComputableInPolyTime.snd eC (encProd encBits encBits)
  have hcall := IsOraclePPTOn.finite_cases (tagEncoding := encFinite iOut.Channel)
    (tag := fun call : WordCodec.Call 2 iOut.Channel => call.request.channel)
    (branch := branch) (call_ch_pt iOut.Channel) fun ⟨j, cj⟩ => by
      fin_cases j
      · have hrun := d0.handle.preprocess (input := eC)
          (hpar.prod (((ComputableInPolyTime.const cj).prod hpay).prod (hund.comp hsw)))
        have hother := d1.normalize.comp ((hpar.comp fC).prod (hdrp.comp (hsw.comp fC)))
        exact hrun.map_with (output := encProd encBits encBits)
          (((ComputableInPolyTime.fst _ _).comp fR).prod
            (hencP.comp (((ComputableInPolyTime.snd _ _).comp fR).prod hother)))
      · have hrun := d1.handle.preprocess (input := eC)
          (hpar.prod (((ComputableInPolyTime.const cj).prod hpay).prod (hdrp.comp hsw)))
        have hother := d0.normalize.comp ((hpar.comp fC).prod (hund.comp (hsw.comp fC)))
        exact hrun.map_with (output := encProd encBits encBits)
          (((ComputableInPolyTime.fst _ _).comp fR).prod
            (hencP.comp (hother.prod ((ComputableInPolyTime.snd _ _).comp fR))))
  refine (hcall.preprocess (WordCodec.callEnc_of_handler 2)).congr
    fun ⟨p, ⟨⟨j, cj⟩, w⟩, sw⟩ _ h st => congrArg (fun m => ProbOracleComp.runWith h m st) ?_
  let c0 := d0.codec p.secParam p.corrupted
  let c1 := d1.codec p.secParam p.corrupted
  let sd := (fin2PiCodec (S := fun k => (M k p.secParam p.corrupted).State) c0 c1).decode sw
  fin_cases j
  all_goals
    dsimp only [branch, wordHandle, SSP.parFinDep, SSP.depSessionInterface, StateT.run,
      ProbOracleComp.lowerWith]
    refine (Functor.map_map _ _ _).trans ?_
    simp only [ProbOracleComp.simulate_map, Functor.map_map]
  · exact congrArg (· <$> _) (funext fun a =>
      Prod.ext rfl (fin2PiCodec_enc_update_zero c0 c1 sd a.2).symm)
  · exact congrArg (· <$> _) (funext fun a =>
      Prod.ext rfl (fin2PiCodec_enc_update_one c0 c1 sd a.2).symm)

private theorem parFin2Cert_init {ι : Fin 2 → Type} {E : (j : Fin 2) → ι j → Type}
    {M : (j : Fin 2) → ℕ → Finset (Fin 2) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin 2) → WordInterface (E j)}
    (d0 : PPTCertificate (M 0) WordInterface.empty (iE 0))
    (d1 : PPTCertificate (M 1) WordInterface.empty (iE 1)) :
    IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
      (fin2PiCodec (d0.codec p.secParam p.corrupted) (d1.codec p.secParam p.corrupted)).enc <$>
        (SSP.parFinDep fun j => M j p.secParam p.corrupted).init) := by
  have h0 := d0.init
  have h1 := d1.init
  refine (by realize_ppt : IsPPTOn (encPPTParam 2) encBits fun p => do
    let w0 ← (d0.codec p.secParam p.corrupted).enc <$> (M 0 p.secParam p.corrupted).init
    let w1 ← (d1.codec p.secParam p.corrupted).enc <$> (M 1 p.secParam p.corrupted).init
    return encProd encBits encBits (w0, w1)).congr fun p => ?_
  dsimp only [SSP.parFinDep]
  simp only [OracleComp.pi_succ, OracleComp.pi_zero, map_pure, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
    Function.comp_def]
  rfl

private theorem parFin2Cert_preserve {ι : Fin 2 → Type} {E : (j : Fin 2) → ι j → Type}
    {M : (j : Fin 2) → ℕ → Finset (Fin 2) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin 2) → WordInterface (E j)}
    (d0 : PPTCertificate (M 0) WordInterface.empty (iE 0))
    (d1 : PPTCertificate (M 1) WordInterface.empty (iE 1))
    (p : PPTParam 2) (req : (SSP.depSessionInterface iE).Channel × List Bool)
    (s : (j : Fin 2) → (M j p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE)
      (fun κ C => fin2PiCodec (d0.codec κ C) (d1.codec κ C)) p req
      ((fin2PiCodec (d0.codec p.secParam p.corrupted)
        (d1.codec p.secParam p.corrupted)).enc s))) :
    res.2.length ≤
      ((fin2PiCodec (d0.codec p.secParam p.corrupted)
        (d1.codec p.secParam p.corrupted)).enc s).length +
        (2 * d0.growth p req.2 + d1.growth p req.2) := by
  rcases req with ⟨⟨j, cj⟩, w⟩
  let c := fin2PiCodec (S := fun k => (M k p.secParam p.corrupted).State)
    (d0.codec p.secParam p.corrupted) (d1.codec p.secParam p.corrupted)
  let s' := c.decode (c.enc s)
  have hcs : (c.enc s').length = (c.enc s).length :=
    congrArg (fun t => (c.enc t).length) (c.decode_enc s)
  fin_cases j
  · dsimp only [wordHandle, SSP.parFinDep, SSP.depSessionInterface, StateT.run,
      ProbOracleComp.lowerWith] at hres
    simp only [Fin.zero_eta, ProbOracleComp.simulate_map, Functor.map_map] at hres
    obtain ⟨⟨r0, s0'⟩, hmem, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have h0 : ((iE 0).reply _ r0, (d0.codec p.secParam p.corrupted).enc s0') ∈
        OracleComp.support (wordHandle (M 0) WordInterface.empty (iE 0) d0.codec p (cj, w)
          ((d0.codec p.secParam p.corrupted).enc (s' 0))) := by
      dsimp only [wordHandle, StateT.run, ProbOracleComp.lowerWith]
      rw [(d0.codec p.secParam p.corrupted).decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨(r0, s0'), hmem, rfl⟩
    have hp := d0.preserve p (cj, w) (s' 0) _ h0
    have hu := (fin2PiCodec_len_zero (S := fun k => (M k p.secParam p.corrupted).State)
      (d0.codec p.secParam p.corrupted) (d1.codec p.secParam p.corrupted) s' s0' hp).2
    exact le_trans hu (by
      change (c.enc s').length + 2 * d0.growth p w ≤
        (c.enc s).length + (2 * d0.growth p w + d1.growth p w)
      omega)
  · dsimp only [wordHandle, SSP.parFinDep, SSP.depSessionInterface, StateT.run,
      ProbOracleComp.lowerWith] at hres
    simp only [Fin.mk_one, ProbOracleComp.simulate_map, Functor.map_map] at hres
    obtain ⟨⟨r1, s1'⟩, hmem, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have h1 : ((iE 1).reply _ r1, (d1.codec p.secParam p.corrupted).enc s1') ∈
        OracleComp.support (wordHandle (M 1) WordInterface.empty (iE 1) d1.codec p (cj, w)
          ((d1.codec p.secParam p.corrupted).enc (s' 1))) := by
      dsimp only [wordHandle, StateT.run, ProbOracleComp.lowerWith]
      rw [(d1.codec p.secParam p.corrupted).decode_enc]
      exact OracleComp.mem_supportWith_map_iff.mpr ⟨(r1, s1'), hmem, rfl⟩
    have hp := d1.preserve p (cj, w) (s' 1) _ h1
    have hu := (fin2PiCodec_len_one (S := fun k => (M k p.secParam p.corrupted).State)
      (d0.codec p.secParam p.corrupted) (d1.codec p.secParam p.corrupted) s' s1' hp).2
    exact le_trans hu (by
      change (c.enc s').length + d1.growth p w ≤
        (c.enc s).length + (2 * d0.growth p w + d1.growth p w)
      omega)

private noncomputable def parFin2Cert {ι : Fin 2 → Type} {E : (j : Fin 2) → ι j → Type}
    {M : (j : Fin 2) → ℕ → Finset (Fin 2) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin 2) → WordInterface (E j)}
    (d0 : PPTCertificate (M 0) WordInterface.empty (iE 0))
    (d1 : PPTCertificate (M 1) WordInterface.empty (iE 1)) :
    PPTCertificate (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE) where
  codec κ C := fin2PiCodec (d0.codec κ C) (d1.codec κ C)
  init := parFin2Cert_init d0 d1
  handle := parFin2_handle_oppt d0 d1
  normalize := WordCodec.normalize_prod
    (fun p : PPTParam 2 => d0.codec p.secParam p.corrupted)
    (fun p : PPTParam 2 => d1.codec p.secParam p.corrupted) d0.normalize d1.normalize
  growth p w := 2 * d0.growth p w + d1.growth p w
  growth_poly := ((PolyBounded.const 2).mul d0.growth_poly).add d1.growth_poly
  preserve := parFin2Cert_preserve d0 d1

/-! ### Per-activation `requestCost` bounds for `hComMulHybridWord` -/

private noncomputable abbrev mulSubIface :=
  SSP.depSessionInterface fun j =>
    WordInterface.exec (hcomMulSubPartyPort j) (hcomMulSubRoutedNetPort j)

private theorem isCostBounded_liftHetMultiParty {α : Type}
    {prog : ProbOracleComp MulPartySpec α} {B : ℕ}
    (hB : OracleComp.IsCostBounded mulPartyIface.requestCost prog B) :
    OracleComp.IsCostBounded mulSubIface.requestCost
      (liftHetMultiParty (NQ := fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j))
        (NR := fun j => RoutedNetR (HComMulSubOut j) (HComMulIdealNR j)) prog) B := by
  induction prog generalizing B with
  | pure a => exact .pure a B
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hB
    rcases op with k | c
    · dsimp only [liftHetMultiParty, OracleComp.interpret, OracleComp.sumHandler]
      refine (OracleComp.IsCostBounded.liftBind (cost := mulSubIface.requestCost)
        (Sum.inl k) (fun r => liftHetMultiParty (cont r))
        (B - mulPartyIface.requestCost (Sum.inl k)) fun r => ih r (hcont r)).mono ?_
      have heq : mulSubIface.requestCost (Sum.inl k) = mulPartyIface.requestCost (Sum.inl k) := rfl
      rw [heq]
      omega
    · dsimp only [liftHetMultiParty, OracleComp.interpret, OracleComp.sumHandler,
        ProbOracleComp.query]
      refine (OracleComp.IsCostBounded.liftBind (cost := mulSubIface.requestCost)
        (Sum.inr ⟨c.session, Sum.inl (c.party, c.input)⟩) (fun r => liftHetMultiParty (cont r))
        (B - mulPartyIface.requestCost (Sum.inr c)) fun r => ih r (hcont r)).mono ?_
      have heq : mulSubIface.requestCost (Sum.inr ⟨c.session, Sum.inl (c.party, c.input)⟩) =
          mulPartyIface.requestCost (Sum.inr c) := rfl
      rw [heq]
      omega

private theorem cb_sample_zero {α : Type} (p : ProbComp α) :
    OracleComp.IsCostBounded mulPartyIface.requestCost
      (ProbOracleComp.sample (spec := MulPartySpec) p) 0 := by
  induction p with
  | pure a => exact .pure a 0
  | liftBind k cont ih =>
    exact (OracleComp.IsCostBounded.liftBind (Sum.inl k) _ 0 fun r => ih r).mono (by rfl)

private theorem cb_bind_uniformBits {β : Type} (n : ℕ)
    {k : List Bool → ProbOracleComp MulPartySpec β} {B : ℕ}
    (hk : ∀ bs, bs.length = n → OracleComp.IsCostBounded mulPartyIface.requestCost (k bs) B) :
    OracleComp.IsCostBounded mulPartyIface.requestCost
      (ProbOracleComp.sample (uniformBits n) >>= k) B := by
  rw [uniformBits, ProbOracleComp.sample_map, bind_map_left]
  refine ((cb_sample_zero _).bind (m := B) ?_).mono (by omega)
  intro r
  exact hk _ (BitString.length_lowBits n r.val)

private theorem cb_qHComAnd (party : Fin 2) (x : HComAndInput) {B : ℕ}
    (h : (encHComAndInput x).length + 4 ≤ B) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd party x) B := by
  refine (OracleComp.IsCostBounded.query (spec := probOracleSpec MulPartySpec)
    (cost := mulPartyIface.requestCost) (Sum.inr ⟨0, party, x⟩)).mono ?_
  have hp := len_encFin2_le party
  change (encProd (encFinEnum (Fin 2)) encHComAndInput (party, x)).length + 1 ≤ B
  enc_len [hp, h]

private def slotCost (E : ℕ) : ℕ := 8 * E + 64

private theorem len_encList_nat_le (E : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, (encNat x).length ≤ E) →
      (encList encNat l).length ≤ l.length * (2 * E + 2)
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := len_encList_nat_le E xs fun y hy => h y (List.mem_cons_of_mem x hy)
    have hcons : (encList encNat (x :: xs)).length ≤
        2 * (encNat x).length + 2 + (encList encNat xs).length := by enc_len
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem cb_commit {ext id : ℕ} (party : Fin 2) (b : Bool) (hid : id < ext) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd party (.commit id b))
      (slotCost (encNat ext).length) := by
  have h := length_encNat_mono hid.le
  refine cb_qHComAnd party _ ?_
  rw [encHComAndInput_apply]
  dsimp only [slotCost]
  enc_len [encHComAndInput_toSum, h]

private theorem cb_queryCommit {ext id : ℕ} (party : Fin 2) (hid : id < ext) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd party (.queryCommit id))
      (slotCost (encNat ext).length) := by
  have h := length_encNat_mono hid.le
  refine cb_qHComAnd party _ ?_
  rw [encHComAndInput_apply]
  dsimp only [slotCost]
  enc_len [encHComAndInput_toSum, h]

private theorem cb_openLin_le {ext m : ℕ} (party : Fin 2) (l : List ℕ)
    (hlen : l.length ≤ m) (hmem : ∀ x ∈ l, x < ext) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd party (.openLin l))
      ((m + 1) * slotCost (encNat ext).length) := by
  have hl := (len_encList_nat_le (encNat ext).length l fun x hx =>
    length_encNat_mono (hmem x hx).le).trans (Nat.mul_le_mul_right _ hlen)
  have hm : m * (2 * (encNat ext).length + 2) ≤ m * slotCost (encNat ext).length :=
    Nat.mul_le_mul_left m (by dsimp only [slotCost]; omega)
  refine cb_qHComAnd party _ ?_
  rw [encHComAndInput_apply, Nat.add_mul, Nat.one_mul]
  dsimp only [slotCost] at hm ⊢
  enc_len [encHComAndInput_toSum, hl, hm]

private theorem cb_queryOpen_le {ext m : ℕ} (party : Fin 2) (l : List ℕ)
    (hlen : l.length ≤ m) (hmem : ∀ x ∈ l, x < ext) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd party (.queryOpen l))
      ((m + 1) * slotCost (encNat ext).length) := by
  have hl := (len_encList_nat_le (encNat ext).length l fun x hx =>
    length_encNat_mono (hmem x hx).le).trans (Nat.mul_le_mul_right _ hlen)
  have hm : m * (2 * (encNat ext).length + 2) ≤ m * slotCost (encNat ext).length :=
    Nat.mul_le_mul_left m (by dsimp only [slotCost]; omega)
  refine cb_qHComAnd party _ ?_
  rw [encHComAndInput_apply, Nat.add_mul, Nat.one_mul]
  dsimp only [slotCost] at hm ⊢
  enc_len [encHComAndInput_toSum, hl, hm]

private theorem cb_openLin3 {ext : ℕ} (party : Fin 2) (l : List ℕ)
    (hlen : l.length ≤ 3) (hmem : ∀ x ∈ l, x < ext) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd party (.openLin l))
      (slotCost (encNat ext).length) := by
  have hl := (len_encList_nat_le (encNat ext).length l fun x hx =>
    length_encNat_mono (hmem x hx).le).trans (Nat.mul_le_mul_right _ hlen)
  refine cb_qHComAnd party _ ?_
  rw [encHComAndInput_apply]
  dsimp only [slotCost]
  enc_len [encHComAndInput_toSum, hl]

private theorem cb_queryOpen3 {ext : ℕ} (party : Fin 2) (l : List ℕ)
    (hlen : l.length ≤ 3) (hmem : ∀ x ∈ l, x < ext) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd party (.queryOpen l))
      (slotCost (encNat ext).length) := by
  have hl := (len_encList_nat_le (encNat ext).length l fun x hx =>
    length_encNat_mono (hmem x hx).le).trans (Nat.mul_le_mul_right _ hlen)
  refine cb_qHComAnd party _ ?_
  rw [encHComAndInput_apply]
  dsimp only [slotCost]
  enc_len [encHComAndInput_toSum, hl]

private theorem cb_qOT {c κ mId j : ℕ} {sp : MulSpec} (party : Fin 2) (x : OTInput (List Bool))
    (hsp : sp.inBounds c = true) (hm : mId < c) (hj : j < mulCheckReps κ)
    (hx : (encOTBitsInput x).length ≤ 6 * κ + 16) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (qOT party ⟨sp, mId, j⟩ x)
      ((κ + 5) * slotCost (encNat (c + c * mulSlotStride κ)).length) := by
  refine (OracleComp.IsCostBounded.query (spec := probOracleSpec MulPartySpec)
    (cost := mulPartyIface.requestCost) (Sum.inr ⟨1, party, ⟨⟨sp, mId, j⟩, x⟩⟩)).mono ?_
  have hcE : (encNat c).length ≤ (encNat (c + c * mulSlotStride κ)).length :=
    length_encNat_mono (Nat.le_add_right _ _)
  have hsp' := len_encMulSpec_le hsp
  have hm' := length_encNat_mono hm.le
  have hj' := len_j_le_kappa hj
  have hp := len_encFin2_le party
  have hκ64 : 64 * κ ≤ κ * slotCost (encNat (c + c * mulSlotStride κ)).length := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left κ (by dsimp only [slotCost]; omega)
  change (encProd (encFinEnum (Fin 2))
    (encSubSessionInput MulOTSID (OTInput (List Bool)) encMulOTSID encOTBitsInput)
    (party, ⟨⟨sp, mId, j⟩, x⟩)).length + 1 ≤ _
  rw [Nat.add_mul]
  dsimp only [slotCost] at hκ64 ⊢
  enc_len [encSubSessionInput_apply, encMulOTSID_apply, hcE, hsp', hm', hj', hp, hx, hκ64]

private theorem cb_commitList {ext : ℕ} (party : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ k, (∀ t < k, slotFn t < ext) →
      OracleComp.IsCostBounded mulPartyIface.requestCost (commitListLoop party slotFn bs k)
        (k * slotCost (encNat ext).length)
  | 0, _ => .pure _ _
  | k + 1, h =>
    ((cb_commitList party slotFn bs k fun t ht => h t (Nat.lt_succ_of_lt ht)).bind fun _ =>
      (cb_commit party _ (h k (Nat.lt_succ_self k))).bind (m := 0) fun _ => .pure _ _).mono
      (by rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem cb_pollCommits {ext : ℕ} (party : Fin 2) (slotFn : ℕ → ℕ) :
    ∀ k, (∀ t < k, slotFn t < ext) →
      OracleComp.IsCostBounded mulPartyIface.requestCost (pollCommitsLoop party slotFn k)
        (k * slotCost (encNat ext).length)
  | 0, _ => .pure _ _
  | k + 1, h =>
    ((cb_pollCommits party slotFn k fun t ht => h t (Nat.lt_succ_of_lt ht)).bind
      (m := slotCost (encNat ext).length) fun ok => by
        cases ok
        · exact .pure _ _
        · exact ((cb_queryCommit party (h k (Nat.lt_succ_self k))).bind (m := 0)
            fun _ => .pure _ _).mono (by omega)).mono
      (by rw [Nat.add_mul, Nat.one_mul])

private theorem cb_openCheckPair {ext : ℕ} (linY linA : ℕ → Bool → List ℕ) (es : List Bool) :
    ∀ k, (∀ t < k, ∀ e, (linY t e).length ≤ 3 ∧ ∀ x ∈ linY t e, x < ext) →
      (∀ t < k, ∀ e, (linA t e).length ≤ 3 ∧ ∀ x ∈ linA t e, x < ext) →
      OracleComp.IsCostBounded mulPartyIface.requestCost (openCheckPairLoop linY linA es k)
        (2 * k * slotCost (encNat ext).length)
  | 0, _, _ => .pure _ _
  | k + 1, hY, hA => by
    have ⟨hYl, hYm⟩ := hY k (Nat.lt_succ_self k) (es.getD k false)
    have ⟨hAl, hAm⟩ := hA k (Nat.lt_succ_self k) (es.getD k false)
    exact ((cb_openCheckPair linY linA es k
        (fun t ht => hY t (Nat.lt_succ_of_lt ht))
        (fun t ht => hA t (Nat.lt_succ_of_lt ht))).bind fun _ =>
      (cb_openLin3 0 _ hYl hYm).bind fun _ =>
        (cb_openLin3 0 _ hAl hAm).bind (m := 0) fun _ => .pure _ _).mono
      (by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.two_mul]; omega)

private theorem cb_checkRecv {ext : ℕ} (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) :
    ∀ k, (∀ t < k, ∀ e, (linY t e).length ≤ 3 ∧ ∀ x ∈ linY t e, x < ext) →
      (∀ t < k, ∀ e, (linA t e).length ≤ 3 ∧ ∀ x ∈ linA t e, x < ext) →
      OracleComp.IsCostBounded mulPartyIface.requestCost
        (checkRecvLoop linY linA vShift es vs ch k) (2 * k * slotCost (encNat ext).length)
  | 0, _, _ => .pure _ _
  | k + 1, hY, hA => by
    have ⟨hYl, hYm⟩ := hY k (Nat.lt_succ_self k) (es.getD k false)
    have ⟨hAl, hAm⟩ := hA k (Nat.lt_succ_self k) (es.getD k false)
    refine ((cb_checkRecv linY linA vShift es vs ch k
        (fun t ht => hY t (Nat.lt_succ_of_lt ht))
        (fun t ht => hA t (Nat.lt_succ_of_lt ht))).bind
      (m := 2 * slotCost (encNat ext).length) fun prev => ?_).mono
      (by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one])
    cases prev with
    | waiting | failed => exact .pure _ _
    | passed _ =>
      exact ((cb_queryOpen3 1 _ hYl hYm).bind fun oy =>
        (cb_queryOpen3 1 _ hAl hAm).bind (m := 0) fun oa => by
          rcases oy with _ | (_ | _ | _ | _) <;> rcases oa with _ | (_ | _ | _ | _) <;>
            dsimp only <;> (try split_ifs) <;> exact .pure _ _).mono (by rw [Nat.two_mul]; omega)

private theorem linB2_bounds {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e y : Bool) :
    (linB2 c κ mId j t e y).length ≤ 3 ∧
      ∀ x ∈ linB2 c κ mId j t e y, x < c + c * mulSlotStride κ := by
  have h1 := slotRecvV_lt hm hj (t := mulCheckReps κ + t + 1) (by dsimp only [mulOTLen]; omega)
  have h2 := slotRecvV_lt hm hj (t := 0) (by dsimp only [mulOTLen]; omega)
  have h3 := slotChoiceC_lt hm hj
  cases e <;> cases y <;> simp only [linB2, ↓reduceIte, Bool.false_eq_true, List.nil_append,
    List.append_nil, List.singleton_append, List.length_cons, List.length_nil, List.mem_cons,
    List.not_mem_nil, or_false]
  all_goals refine ⟨by omega, ?_⟩
  all_goals rintro x hx; rcases hx with rfl | rfl | rfl <;> assumption

private theorem cb_openB2 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (es ys : List Bool) :
    ∀ k, k ≤ mulCheckReps κ →
      OracleComp.IsCostBounded mulPartyIface.requestCost (openB2Loop c κ mId j es ys k)
        (k * slotCost (encNat (c + c * mulSlotStride κ)).length)
  | 0, _ => .pure _ _
  | k + 1, hk => by
    have ⟨hl, hmem⟩ := linB2_bounds hm hj (t := k) (by omega) (es.getD k false) (ys.getD k false)
    exact ((cb_openB2 hm hj es ys k (by omega)).bind fun _ =>
      (cb_openLin3 1 _ hl hmem).bind (m := 0) fun _ => .pure _ _).mono
      (by rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem cb_verifyB2 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (R : Bool) (rM uM es : List Bool) :
    ∀ k, k ≤ mulCheckReps κ →
      OracleComp.IsCostBounded mulPartyIface.requestCost (verifyB2Loop c κ mId j R rM uM es k)
        (k * slotCost (encNat (c + c * mulSlotStride κ)).length)
  | 0, _ => .pure _ _
  | k + 1, hk => by
    refine ((cb_verifyB2 hm hj R rM uM es k (by omega)).bind
      (m := slotCost (encNat (c + c * mulSlotStride κ)).length) fun prev => ?_).mono
      (by rw [Nat.add_mul, Nat.one_mul])
    cases prev with
    | waiting | failed => exact .pure _ _
    | passed _ =>
      have ⟨hl, hmem⟩ := linB2_bounds hm hj (t := k) (by omega) (es.getD k false)
        (rM.getD (mulCheckReps κ + k) false ^^ (es.getD k false && R))
      exact ((cb_queryOpen3 0 _ hl hmem).bind (m := 0) fun ob => by
        rcases ob with _ | (_ | _ | _ | _) <;> dsimp only <;> (try split_ifs) <;>
          exact .pure _ _).mono (by omega)

private theorem linY1_bounds {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linY1 c κ mId j t e).length ≤ 3 ∧ ∀ x ∈ linY1 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have h1 := slotMaskR_lt hm hj (t := t) (by omega)
  have h2 := slotR_lt (κ := κ) hm
  cases e <;> simp only [linY1, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false] <;>
    exact ⟨by omega, by rintro x (rfl | rfl) <;> assumption⟩

private theorem linA1_bounds {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linA1 c κ mId j t e).length ≤ 3 ∧ ∀ x ∈ linA1 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have h1 := slotMaskU_lt hm hj (t := t + 1) (by dsimp only [mulOTLen]; omega)
  have h2 := slotMaskU_lt hm hj (t := 0) (by dsimp only [mulOTLen]; omega)
  cases e <;> simp only [linA1, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false] <;>
    exact ⟨by omega, by rintro x (rfl | rfl) <;> assumption⟩

private theorem linY2_bounds {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linY2 c κ mId j t e).length ≤ 3 ∧ ∀ x ∈ linY2 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have h1 := slotMaskR_lt hm hj (t := mulCheckReps κ + t) (by omega)
  have h2 := slotR_lt (κ := κ) hm
  cases e <;> simp only [linY2, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false] <;>
    exact ⟨by omega, by rintro x (rfl | rfl) <;> assumption⟩

private theorem linA2_bounds {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linA2 c κ mId j t e).length ≤ 3 ∧ ∀ x ∈ linA2 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have h1 := slotMaskU_lt hm hj (t := mulCheckReps κ + t + 1) (by dsimp only [mulOTLen]; omega)
  have h2 := slotMaskU_lt hm hj (t := 0) (by dsimp only [mulOTLen]; omega)
  cases e <;> simp only [linA2, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false] <;>
    exact ⟨by omega, by rintro x (rfl | rfl) <;> assumption⟩

private theorem linD_bounds {c κ mId idA : ℕ} (hm : mId < c) (ha : idA < c) :
    (linD c κ mId idA).length ≤ 3 ∧ ∀ x ∈ linD c κ mId idA, x < c + c * mulSlotStride κ :=
  ⟨by simp [linD], by
    intro x hx
    simp only [linD, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact slotR_lt hm
    · omega⟩

private theorem linE_bounds {c κ mId idB : ℕ} (hm : mId < c) (hb : idB < c) :
    (linE c κ mId idB).length ≤ mulCheckReps κ + 1 ∧
      ∀ x ∈ linE c κ mId idB, x < c + c * mulSlotStride κ := by
  refine ⟨by simp [linE], fun x hx => ?_⟩
  simp only [linE, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with ⟨j, hj, rfl⟩ | rfl
  · exact slotChoiceC_lt hm hj
  · omega

private theorem linCheckU_bounds {c κ mId idU : ℕ} (hm : mId < c) (hu : idU < c) (e : Bool) :
    (linCheckU c κ mId idU e).length ≤ mulCheckReps κ + 2 ∧
      ∀ x ∈ linCheckU c κ mId idU e, x < c + c * mulSlotStride κ := by
  refine ⟨by cases e <;> simp [linCheckU], fun x hx => ?_⟩
  simp only [linCheckU, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with (⟨j, hj, rfl⟩ | he) | rfl
  · exact slotMaskU_lt hm hj (by dsimp only [mulOTLen]; omega)
  · cases e <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_singleton,
      List.not_mem_nil] at he
    exact he ▸ slotR_lt hm
  · omega

private theorem linCheckV_bounds {c κ mId idV : ℕ} (hm : mId < c) (hv : idV < c) (d : Bool) :
    (linCheckV c κ mId idV d).length ≤ 2 * mulCheckReps κ + 1 ∧
      ∀ x ∈ linCheckV c κ mId idV d, x < c + c * mulSlotStride κ := by
  refine ⟨by cases d <;> simp [linCheckV] <;> omega, fun x hx => ?_⟩
  simp only [linCheckV, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with (⟨j, hj, rfl⟩ | hd) | rfl
  · exact slotRecvV_lt hm hj (by dsimp only [mulOTLen]; omega)
  · cases d <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_map, List.mem_range,
      List.not_mem_nil] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    exact slotChoiceC_lt hm hj
  · omega

private def mulNetBudget (c κ : ℕ) : ℕ :=
  (16 * κ + 32) * slotCost (encNat (c + c * mulSlotStride κ)).length

private theorem cb_partyHandle (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComMulInput)
    (s : HComMulHybridWordState) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulPartyHandleWord c C i x s)
      ((hcomMulPartyPort.query (i, x)).length + 16) := by
  have hle : ∀ y : HComAndInput, (encHComAndInput y).length ≤ (encHComMulInput x).length →
      OracleComp.IsCostBounded mulPartyIface.requestCost (qHComAnd i y)
        ((hcomMulPartyPort.query (i, x)).length + 16) := fun y hy => by
    refine cb_qHComAnd i y ?_
    have hq : (encHComMulInput x).length ≤ (hcomMulPartyPort.query (i, x)).length := by
      change _ ≤ (encProd (encFinEnum (Fin 2)) encHComMulInput (i, x)).length
      enc_len
    omega
  dsimp only [hComMulPartyHandleWord]
  by_cases hiC : i ∈ C
  · simp only [hiC, ↓reduceIte]; exact .pure _ _
  simp only [hiC, ↓reduceIte]
  cases x with
  | commit _ _ | openLin _ | queryCommit _ | queryOpen _ | proveAnd _ _ _ | queryAnd _ _ _ =>
    dsimp only
    split_ifs <;> try exact .pure _ _
    all_goals
      refine ((hle _ ?_).bind (m := 0) fun _ => .pure _ _).mono (by omega)
      rw [encHComAndInput_apply, encHComMulInput_apply]
      enc_len [encHComAndInput_toSum, encHComMulInput_toSum]
  | reqMul _ _ => dsimp only; split_ifs <;> exact .pure _ _
  | queryMul _ =>
    dsimp only
    repeat' (first | exact .pure _ _ | split)

private theorem cb_netP0_ot (c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ => True
      | _ => False) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetP0Word c κ ∅ q s)
      (mulNetBudget c κ) := by
  let S := slotCost (encNat (c + c * mulSlotStride κ)).length
  have hK : mulCheckReps κ = κ + 1 := rfl
  have hL : mulOTLen κ = 2 * (κ + 1) + 1 := rfl
  simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte]
  cases q with
  | initR mId =>
    dsimp only [mulNetInitRWord]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ((cb_sample_zero _).bind fun _ =>
      (cb_commit 0 _ (slotR_lt h.1.1.1)).bind (m := 0) fun _ => .pure _ _).mono
      (by simpa [mulNetBudget, S] using Nat.mul_le_mul_right S (by omega : 1 ≤ 16 * κ + 32))
  | startOT0 mId j =>
    dsimp only [mulNetStartOT0Word]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p0.req mId <;> cases s.p0.rBit.lookup mId
    all_goals try exact .pure _ _
    refine cb_bind_uniformBits _ fun rM _ => cb_bind_uniformBits _ fun uM hu => ?_
    have hsend (r : Bool) :
        (encOTBitsInput (.send ⟨uM, List.zipWith (· ^^ ·) uM (r :: rM)⟩)).length ≤
          6 * κ + 16 := by
      have hz : (List.zipWith (· ^^ ·) uM (r :: rM)).length ≤ uM.length := by simp
      change (encSum encOTBitsMsgs (encSilentOption encBool) (.inl _)).length ≤ _
      enc_len [encOTBitsMsgs_apply, hu, hz, hL]
    refine ((cb_commitList 0 _ rM _ fun t ht => slotMaskR_lt h.1.1.1 h.1.1.2 ht).bind fun _ =>
      (cb_commitList 0 _ uM _ fun t ht => slotMaskU_lt h.1.1.1 h.1.1.2 ht).bind fun _ =>
        (cb_qOT 0 _ (lookupMulReq_inBounds hreq) h.1.1.1 h.1.1.2 (hsend _)).bind (m := 0)
          fun _ => .pure _ _).mono ?_
    change (2 * mulCheckReps κ) * S + (mulOTLen κ * S + ((κ + 5) * S + 0)) ≤ (16 * κ + 32) * S
    rw [Nat.add_zero, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right S (by omega)
  | respondChal1 mId j es =>
    dsimp only [mulNetRespondChal1Word]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ((cb_openCheckPair _ _ es _
        (fun t ht => linY1_bounds h.1.1.1.1.1 h.1.1.1.1.2 ht)
        (fun t ht => linA1_bounds h.1.1.1.1.1 h.1.1.1.1.2 ht)).bind (m := 0)
      fun _ => .pure _ _).mono (by rw [Nat.add_zero]; exact Nat.mul_le_mul_right S (by omega))
  | _ => exact hq.elim

private theorem cb_netP0_chal (c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .sendChal2 _ _ | .verifyChal2 _ _ => True
      | _ => False) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetP0Word c κ ∅ q s)
      (mulNetBudget c κ) := by
  let S := slotCost (encNat (c + c * mulSlotStride κ)).length
  have hK : mulCheckReps κ = κ + 1 := rfl
  have hL : mulOTLen κ = 2 * (κ + 1) + 1 := rfl
  simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte]
  cases q with
  | sendChal2 mId j =>
    dsimp only [mulNetSendChal2Word]
    cases s.p0.chal2.lookup (mId, j) <;> dsimp only <;> split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ((cb_queryCommit 0 (slotChoiceC_lt h.1.1 h.1.2)).bind fun _ =>
      (cb_pollCommits 0 _ _ fun t ht => slotRecvV_lt h.1.1 h.1.2 ht).bind
        (m := 2 * mulCheckReps κ * S) fun _ => ?_).mono ?_
    · split_ifs <;> try exact .pure _ _
      exact cb_bind_uniformBits _ fun es _ =>
        ((cb_openCheckPair _ _ es _ (fun t ht => linY2_bounds h.1.1 h.1.2 ht)
          (fun t ht => linA2_bounds h.1.1 h.1.2 ht)).bind (m := 0) fun _ => .pure _ _).mono
          (by rw [Nat.add_zero])
    · change S + (mulOTLen κ * S + 2 * mulCheckReps κ * S) ≤ (16 * κ + 32) * S
      calc S + (mulOTLen κ * S + 2 * mulCheckReps κ * S)
          = (1 + mulOTLen κ + 2 * mulCheckReps κ) * S := by ring
        _ ≤ (16 * κ + 32) * S := Nat.mul_le_mul_right S (by omega)
  | verifyChal2 mId j =>
    dsimp only [mulNetVerifyChal2Word]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases s.p0.rBit.lookup mId <;> cases s.p0.otData.lookup (mId, j) <;>
      cases s.p0.chal2.lookup (mId, j)
    all_goals try exact .pure _ _
    exact ((cb_verifyB2 h.1.1.1 h.1.1.2 _ _ _ _ _ le_rfl).bind (m := 0) fun r => by
      cases r <;> exact .pure _ _).mono
        (by rw [Nat.add_zero]; exact Nat.mul_le_mul_right S (by omega))
  | _ => exact hq.elim

private theorem cb_netP0_late (c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ | .sendChal2 _ _ | .verifyChal2 _ _ => False
      | _ => True) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetP0Word c κ ∅ q s)
      (mulNetBudget c κ) := by
  let S := slotCost (encNat (c + c * mulSlotStride κ)).length
  have hK : mulCheckReps κ = κ + 1 := rfl
  simp only [hComMulNetP0Word, Finset.notMem_empty, ↓reduceIte]
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _ => exact hq.elim
  | openD mId =>
    dsimp only [mulNetOpenDWord]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p0.req mId <;> cases s.p0.rBit.lookup mId
    all_goals try exact .pure _ _
    rename_i sp _
    dsimp only
    cases s.p0.bits.lookup sp.idA <;> try exact .pure _ _
    have ⟨hl, hmem⟩ := linD_bounds (κ := κ) h.1.1.1 (mulSpec_bounds (lookupMulReq_inBounds hreq)).1
    exact ((cb_openLin3 0 _ hl hmem).bind (m := 0) fun _ => .pure _ _).mono
      (by simpa [mulNetBudget, S] using Nat.mul_le_mul_right S (by omega : 1 ≤ 16 * κ + 32))
  | commitU mId =>
    dsimp only [mulNetCommitUWord]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p0.req mId <;> cases s.p0.rBit.lookup mId <;>
      cases s.p0.beaverD.lookup mId
    all_goals try exact .pure _ _
    rename_i sp _ _
    obtain ⟨_, hb, hu, _⟩ := mulSpec_bounds (lookupMulReq_inBounds hreq)
    dsimp only; split_ifs <;> try exact .pure _ _
    have ⟨hEl, hEm⟩ := linE_bounds (κ := κ) h.1.1 hb
    refine ((cb_queryOpen_le 0 _ hEl hEm).bind (m := (mulCheckReps κ + 4) * S) fun oe => ?_).mono ?_
    · rcases oe with _ | (_ | ⟨_, e⟩ | _ | _) <;> try exact .pure _ _
      have ⟨hUl, hUm⟩ := linCheckU_bounds (κ := κ) h.1.1 hu e
      exact ((cb_commit 0 _ (show sp.idU < c + c * mulSlotStride κ by omega)).bind fun _ =>
        (cb_openLin_le 0 _ hUl hUm).bind (m := 0) fun _ => .pure _ _).mono (by
          change S + ((mulCheckReps κ + 2 + 1) * S + 0) ≤ (mulCheckReps κ + 4) * S
          exact le_of_eq (by ring))
    · change (mulCheckReps κ + 1 + 1) * S + (mulCheckReps κ + 4) * S ≤ (16 * κ + 32) * S
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right S (by omega)
  | finish0 mId =>
    dsimp only [mulNetFinish0Word]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p0.req mId <;> cases s.p0.beaverD.lookup mId <;>
      cases s.p0.beaverU.lookup mId
    all_goals try exact .pure _ _
    rename_i sp d _
    have ⟨hVl, hVm⟩ := linCheckV_bounds (κ := κ) h.1.1
      (mulSpec_bounds (lookupMulReq_inBounds hreq)).2.2.2 d
    exact ((cb_queryOpen_le 0 _ hVl hVm).bind (m := 0) fun ov => by
      rcases ov with _ | (_ | ⟨_, _ | _⟩ | _ | _) <;> exact .pure _ _).mono
      (by rw [Nat.add_zero]; exact Nat.mul_le_mul_right S (by omega))
  | abortParty _ _ => dsimp only [mulNetAbort0Word]; split_ifs <;> exact .pure _ _
  | _ => exact .pure _ _

private theorem cb_netP0 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulHybridWordState) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetP0Word c κ C q s)
      (mulNetBudget c κ) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [hComMulNetP0Word, h0, ↓reduceIte]; cases q <;> exact .pure _ _
  rw [show hComMulNetP0Word c κ C q s = hComMulNetP0Word c κ ∅ q s by simp [hComMulNetP0Word, h0]]
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ => exact cb_netP0_ot c κ s _ trivial
  | sendChal2 _ _ | verifyChal2 _ _ => exact cb_netP0_chal c κ s _ trivial
  | _ => exact cb_netP0_late c κ s _ trivial

private theorem sc_one_add_le {a b S : ℕ} (h : 1 + a ≤ b) : S + a * S ≤ b * S := by
  calc S + a * S = (1 + a) * S := by ring
    _ ≤ b * S := Nat.mul_le_mul_right S h

private theorem sc_one_add_zero_le {a b S : ℕ} (h : 1 + a ≤ b) : S + (a * S + 0) ≤ b * S := by
  rw [Nat.add_zero]
  exact sc_one_add_le h

private theorem cb_netP1_ot (c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ => True
      | _ => False) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetP1Word c κ ∅ q s)
      (mulNetBudget c κ) := by
  let S := slotCost (encNat (c + c * mulSlotStride κ)).length
  have hK : mulCheckReps κ = κ + 1 := rfl
  have hL : mulOTLen κ = 2 * (κ + 1) + 1 := rfl
  simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte]
  cases q with
  | startOT1 mId j =>
    dsimp only [mulNetStartOT1Word]
    split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p1.req mId <;> try exact .pure _ _
    refine ((cb_sample_zero _).bind fun ch =>
      (cb_qOT 1 (.choose ch) (lookupMulReq_inBounds hreq) h.1.1.1 h.1.1.2 ?_).bind (m := 0)
        fun _ => .pure _ _).mono (by
          rw [Nat.zero_add, Nat.add_zero]
          exact Nat.mul_le_mul_right S (by omega))
    cases ch
    all_goals
      change 3 ≤ _
      omega
  | commitOT1 mId j =>
    dsimp only [mulNetCommitOT1Word]
    split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p1.req mId <;> cases s.p1.choice.lookup (mId, j)
    all_goals try exact .pure _ _
    refine ((cb_qOT 1 .query (lookupMulReq_inBounds hreq) h.1.1.1 h.1.1.2 (by
        change 1 ≤ _
        omega)).bind (m := (mulOTLen κ + 1) * S) fun out => ?_).mono ?_
    · rcases out with _ | (vs | _) <;> try exact .pure _ _
      dsimp only
      split_ifs <;> try exact .pure _ _
      exact ((cb_commit 1 _ (slotChoiceC_lt h.1.1.1 h.1.1.2)).bind fun _ =>
        (cb_commitList 1 _ vs _ fun t ht => slotRecvV_lt h.1.1.1 h.1.1.2 ht).bind (m := 0)
          fun _ => .pure _ _).mono (sc_one_add_zero_le (b := mulOTLen κ + 1) (by omega))
    · change (κ + 5) * S + (mulOTLen κ + 1) * S ≤ (16 * κ + 32) * S
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right S (by omega)
  | check0Com mId j =>
    dsimp only [mulNetCheck0ComWord]
    split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ((cb_queryCommit 1 (slotR_lt h.1.1.1.1)).bind fun _ =>
      (cb_pollCommits 1 _ _ fun t ht => slotMaskR_lt h.1.1.1.1 h.1.1.1.2 ht).bind fun _ =>
        (cb_pollCommits 1 _ _ fun t ht => slotMaskU_lt h.1.1.1.1 h.1.1.1.2 ht).bind (m := 0)
          fun _ => by split_ifs <;> exact .pure _ _).mono ?_
    change S + (2 * mulCheckReps κ * S + (mulOTLen κ * S + 0)) ≤ (16 * κ + 32) * S
    calc S + (2 * mulCheckReps κ * S + (mulOTLen κ * S + 0))
        = (1 + 2 * mulCheckReps κ + mulOTLen κ) * S := by ring
      _ ≤ (16 * κ + 32) * S := Nat.mul_le_mul_right S (by omega)
  | _ => exact hq.elim

private theorem cb_netP1_chal (c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .sendChal1 _ _ | .verifyChal1 _ _ | .respondChal2 _ _ _ => True
      | _ => False) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetP1Word c κ ∅ q s)
      (mulNetBudget c κ) := by
  let S := slotCost (encNat (c + c * mulSlotStride κ)).length
  have hK : mulCheckReps κ = κ + 1 := rfl
  simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte]
  cases q with
  | sendChal1 mId j =>
    dsimp only [mulNetSendChal1Word]
    cases s.p1.chal1.lookup (mId, j) <;> dsimp only <;> split_ifs <;> try exact .pure _ _
    exact cb_bind_uniformBits _ fun _ _ => .pure _ _
  | verifyChal1 mId j =>
    dsimp only [mulNetVerifyChal1Word]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
      cases s.p1.chal1.lookup (mId, j)
    all_goals try exact .pure _ _
    exact ((cb_checkRecv _ _ 0 _ _ _ _
        (fun t ht => linY1_bounds h.1.1.1 h.1.1.2 ht)
        (fun t ht => linA1_bounds h.1.1.1 h.1.1.2 ht)).bind (m := 0) fun r => by
      cases r <;> exact .pure _ _).mono
        (by rw [Nat.add_zero]; exact Nat.mul_le_mul_right S (by omega))
  | respondChal2 mId j es =>
    dsimp only [mulNetRespondChal2Word]; split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j)
    all_goals try exact .pure _ _
    refine ((cb_checkRecv _ _ _ es _ _ _
        (fun t ht => linY2_bounds h.1.1.1.1.1 h.1.1.1.1.2 ht)
        (fun t ht => linA2_bounds h.1.1.1.1.1 h.1.1.1.1.2 ht)).bind
      (m := mulCheckReps κ * S) fun r => ?_).mono ?_
    · rcases r with _ | ys | _ <;> try exact .pure _ _
      exact ((cb_openB2 h.1.1.1.1.1 h.1.1.1.1.2 es ys _ le_rfl).bind (m := 0)
        fun _ => .pure _ _).mono (by rw [Nat.add_zero])
    · change 2 * mulCheckReps κ * S + mulCheckReps κ * S ≤ (16 * κ + 32) * S
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right S (by omega)
  | _ => exact hq.elim

private theorem cb_netP1_late (c κ : ℕ) (s : HComMulHybridWordState) (q : MulNetQ)
    (hq : match q with
      | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ | .sendChal1 _ _
      | .verifyChal1 _ _ | .respondChal2 _ _ _ => False
      | _ => True) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetP1Word c κ ∅ q s)
      (mulNetBudget c κ) := by
  let S := slotCost (encNat (c + c * mulSlotStride κ)).length
  have hK : mulCheckReps κ = κ + 1 := rfl
  simp only [hComMulNetP1Word, Finset.notMem_empty, ↓reduceIte]
  cases q with
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _
  | verifyChal1 _ _ | respondChal2 _ _ _ => exact hq.elim
  | openE mId =>
    dsimp only [mulNetOpenEWord]
    split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p1.req mId <;> try exact .pure _ _
    rename_i sp
    dsimp only
    cases s.p1.bits.lookup sp.idB <;> try exact .pure _ _
    have ⟨hl, hmem⟩ := linE_bounds (κ := κ) h.1.1.1
      (mulSpec_bounds (lookupMulReq_inBounds hreq)).2.1
    exact ((cb_openLin_le 1 _ hl hmem).bind (m := 0) fun _ => .pure _ _).mono
      (le_trans (Nat.add_zero _).le (Nat.mul_le_mul_right S (by omega)))
  | commitV mId =>
    dsimp only [mulNetCommitVWord]
    split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p1.req mId <;> cases s.p1.beaverE.lookup mId
    all_goals try exact .pure _ _
    rename_i sp _
    obtain ⟨ha, _, _, hv⟩ := mulSpec_bounds (lookupMulReq_inBounds hreq)
    dsimp only
    split_ifs <;> try exact .pure _ _
    have ⟨hDl, hDm⟩ := linD_bounds (κ := κ) h.1.1 ha
    refine ((cb_queryOpen3 1 _ hDl hDm).bind (m := (2 * mulCheckReps κ + 3) * S) fun od => ?_).mono
      ?_
    · rcases od with _ | (_ | ⟨_, d⟩ | _ | _) <;> try exact .pure _ _
      have ⟨hVl, hVm⟩ := linCheckV_bounds (κ := κ) h.1.1 hv d
      exact ((cb_commit 1 _ (show sp.idV < c + c * mulSlotStride κ by omega)).bind fun _ =>
        (cb_openLin_le 1 _ hVl hVm).bind (m := 0) fun _ => .pure _ _).mono
          (sc_one_add_zero_le (b := 2 * mulCheckReps κ + 3) (by omega))
    · exact sc_one_add_le (b := 16 * κ + 32) (by omega)
  | finish1 mId =>
    dsimp only [mulNetFinish1Word]
    split_ifs with h <;> try exact .pure _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hreq : lookupMulReq c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;>
      cases s.p1.beaverV.lookup mId
    all_goals try exact .pure _ _
    rename_i sp e _
    obtain ⟨ha, _, hu, _⟩ := mulSpec_bounds (lookupMulReq_inBounds hreq)
    have ⟨hDl, hDm⟩ := linD_bounds (κ := κ) h.1.1 ha
    have ⟨hUl, hUm⟩ := linCheckU_bounds (κ := κ) h.1.1 hu e
    refine ((cb_queryOpen3 1 _ hDl hDm).bind fun _ =>
      (cb_queryOpen_le 1 _ hUl hUm).bind (m := 0) fun _ => by
        repeat' (first | exact .pure _ _ | split)).mono ?_
    exact sc_one_add_zero_le (b := 16 * κ + 32) (by omega)
  | abortParty _ _ =>
    dsimp only [mulNetAbort1Word]
    split_ifs <;> exact .pure _ _
  | _ => exact .pure _ _

private theorem cb_netHandle (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulNetHandleWord c κ C q s)
      (mulNetBudget c κ) := by
  have hp1 : ∀ q', OracleComp.IsCostBounded mulPartyIface.requestCost
      (hComMulNetP1Word c κ C q' s) (mulNetBudget c κ) := fun q' => by
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [hComMulNetP1Word, h1, ↓reduceIte]; cases q' <;> exact .pure _ _
    · rw [show hComMulNetP1Word c κ C q' s = hComMulNetP1Word c κ ∅ q' s by
        simp [hComMulNetP1Word, h1]]
      cases q' with
      | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ => exact cb_netP1_ot c κ s _ trivial
      | sendChal1 _ _ | verifyChal1 _ _ | respondChal2 _ _ _ => exact cb_netP1_chal c κ s _ trivial
      | _ => exact cb_netP1_late c κ s _ trivial
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
  | openD _ | commitU _ | finish0 _ =>
    dsimp only [hComMulNetHandleWord]
    exact cb_netP0 c κ C _ s
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
  | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ =>
    dsimp only [hComMulNetHandleWord]
    exact hp1 _
  | abortParty mId p =>
    fin_cases p
    · exact cb_netP0 c κ C (.abortParty mId 0) s
    · exact hp1 (.abortParty mId 1)

/-! ### Composed strict-PPT certificate `hComMulWordProtocol_isPPT` -/

private noncomputable def hComMulCompBudget (cap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  mulNetBudget (cap p.secParam) p.secParam +
    (hcomMulPartyPort.query (hcomMulPartyPort.queryDecoder.decode w)).length +
    (hcomMulCompNetPort.query (hcomMulCompNetPort.queryDecoder.decode w)).length + 32

private theorem computable_hComMulCompBudget {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool => hComMulCompBudget cap x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
  let eX := encProd (encPPTParam 2) encBits
  have hκ : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam) eX encUnary := by
    realize_ppt
  have hw : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.2) eX encBits := .snd _ _
  have hE := ComputableInPolyTime.length_bits_comp
    ((computable_mulExtCap hcap).comp hκ).encoding_comp
  have hP := ComputableInPolyTime.length_bits_comp
    (hcomMulPartyPort.queryDecoder.computableInPolyTime.encoding_comp.comp hw)
  have hN := ComputableInPolyTime.length_bits_comp
    (hcomMulCompNetPort.queryDecoder.computableInPolyTime.encoding_comp.comp hw)
  have hnet := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 16) hκ) (.const 32))
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 8) hE) (.const 64))
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hnet hP) hN) (.const 32)

private theorem cb_pkgWrap_hComMulHybridWord (cap : ℕ → ℕ) (p : PPTParam 2)
    (req : (WordInterface.protocol hcomMulPartyPort hcomMulCompNetPort).Channel × List Bool)
    (s : HComMulHybridWordState) :
    OracleComp.IsCostBounded mulSubIface.requestCost
      (((pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin 2) ×
          RoutedNetR (HComMulSubOut i) (HComMulIdealNR i)))
        (hComMulHybridWord cap p.secParam p.corrupted)).handle
        ((WordInterface.protocol hcomMulPartyPort hcomMulCompNetPort).decodeQuery req.1 req.2)).run
        s)
      (hComMulCompBudget cap p req.2) := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      pkgMultiHybridWrap, hComMulHybridWord, StateT.run]
    refine (isCostBounded_liftHetMultiParty
      (cb_partyHandle (cap p.secParam) p.corrupted _ _ s)).mono ?_
    simp only [hComMulCompBudget, Prod.mk.eta]
    omega
  · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
    cases hq : hcomMulCompNetPort.queryDecoder.decode w with
    | outer nq =>
      dsimp only [pkgMultiHybridWrap]
      simp only [StateT.run_map]
      dsimp only [hComMulHybridWord, StateT.run]
      rw [liftHetMultiParty_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      refine (isCostBounded_liftHetMultiParty
        (cb_netHandle (cap p.secParam) p.secParam p.corrupted nq s)).mono ?_
      dsimp only [hComMulCompBudget]
      omega
    | sub j sq =>
      dsimp only [pkgMultiHybridWrap, StateT.run, StateT.lift]
      simp only [bind_pure_comp, Functor.map_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      refine (OracleComp.IsCostBounded.query (cost := mulSubIface.requestCost)
        (Sum.inr ⟨j, Sum.inr sq⟩)).mono ?_
      have hsub : ((hcomMulSubRoutedNetPort j).query sq).length ≤
          (hcomMulCompNetPort.query (.sub j sq)).length := by
        change _ ≤ (true :: encProd (encFinite (Fin 2)) encBits
          (j, (hcomMulSubRoutedNetPort j).query sq)).length
        enc_len
      dsimp only [hComMulCompBudget, WordInterface.requestCost, Sum.elim_inr, mulSubIface,
        SSP.depSessionInterface, WordInterface.exec, WordInterface.sum, WordInterface.net]
      rw [hq]
      omega

/-- In the composed two-party word-port UC model over `(hcomMulPartyPort, hcomMulCompNetPort)`,
`hComMulWordProtocol cap` is uniform strict PPT whenever `cap` is computable in polynomial time
from unary `κ` to binary `encNat`. -/
theorem hComMulWordProtocol_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulWordProtocol cap).IsPPT hcomMulPartyPort hcomMulCompNetPort := by
  obtain ⟨d0, hd0⟩ := fHComAndWord_exists_linear_cert (computable_mulExtCap hcap)
  obtain ⟨d1, hd1⟩ := fMulOTWord_exists_linear_cert (computable_mulOTLen_unary .id')
  let M := fun (j : Fin 2) κ C => corruptRouter C (hComMulWordIdealSubs cap j κ C)
  let iE := fun j : Fin 2 =>
    WordInterface.exec (hcomMulSubPartyPort j) (hcomMulSubRoutedNetPort j)
  let d : PPTCertificate (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE) := parFin2Cert (M := M) (iE := iE) d0 d1
  let a := (hComMulHybridWordCert hcap).hetMultiHybridWrap hcomMulSubRoutedNetPort
  refine a.isPPT_comp_of_steady d (fun p b w => ?_) (hComMulCompBudget cap)
    (computable_hComMulCompBudget hcap) (cb_pkgWrap_hComMulHybridWord cap)
    (fun _ => 384) (.const 384) fun p q s y hy => ?_
  · simp only [a, PPTCertificate.hetMultiHybridWrap_growth, hComMulHybridWordCert]
    exact le_rfl
  · rcases q with ⟨j, qj⟩
    dsimp only [hetSessionRouter, SSP.parFinDep, StateT.run, ProbOracleComp.lowerWith] at hy
    rw [ProbOracleComp.simulate_map] at hy
    obtain ⟨⟨rj, sj'⟩, hmem, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    let R := ((d.codec p.secParam p.corrupted).enc s).length
    fin_cases j
    · obtain ⟨hrep, hst⟩ := hd0 p qj (s 0) (rj, sj') hmem
      let L := ((WordInterface.protocol hcomAndPartyPort
        (hcomAndPartyPort.sum hcomAndBackPort)).request qj).length
      obtain ⟨hs0, hu0⟩ := fin2PiCodec_len_zero (S := fun k => (M k p.secParam p.corrupted).State)
        (d0.codec p.secParam p.corrupted) (d1.codec p.secParam p.corrupted) s sj'
        (k := 32 * L + 192) (le_trans hst (Nat.add_assoc _ _ _).le)
      have hs0' : ((d0.codec p.secParam p.corrupted).enc (s 0)).length ≤ R := hs0
      have hrep' : ((d0.codec p.secParam p.corrupted).enc (s 0)).length + 32 * L + 192 ≤
          R + 384 * (L + 1) := by omega
      exact ⟨le_trans hrep hrep',
        le_trans hu0 (Nat.add_le_add_left (show 2 * (32 * L + 192) ≤ 384 * (L + 1) by omega) R)⟩
    · obtain ⟨hrep, hst⟩ := hd1 p qj (s 1) (rj, sj') hmem
      let L := ((WordInterface.protocol mulOTPartyPort
        (mulOTPartyPort.sum mulOTBackPort)).request qj).length
      obtain ⟨hs1, hu1⟩ := fin2PiCodec_len_one (S := fun k => (M k p.secParam p.corrupted).State)
        (d0.codec p.secParam p.corrupted) (d1.codec p.secParam p.corrupted) s sj'
        (k := 16 * L + 64) (le_trans hst (Nat.add_assoc _ _ _).le)
      have hs1' : ((d1.codec p.secParam p.corrupted).enc (s 1)).length ≤ R := hs1
      have hrep' : ((d1.codec p.secParam p.corrupted).enc (s 1)).length + 16 * L + 64 ≤
          R + 384 * (L + 1) := by omega
      exact ⟨le_trans hrep hrep',
        le_trans hu1 (Nat.add_le_add_left (show 16 * L + 64 ≤ 384 * (L + 1) by omega) R)⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/- `hComMulHybridWord_isPPT`, `hComMulWordIdealSubs_isPPT`, and `hComMulWordProtocol_isPPT`
instantiate cleanly on constant capacity `4`, zero-capacity boundary `0`, and linear capacity
`κ ↦ κ + 4`. -/
private example :
    (hComMulHybridWord (fun _ => 4)).IsPPT hcomMulPartyPort mulNetPort hcomMulSubPartyPort ∧
      (hComMulWordProtocol (fun _ => 4)).IsPPT hcomMulPartyPort hcomMulCompNetPort ∧
      (hComMulWordProtocol (fun _ => 0)).IsPPT hcomMulPartyPort hcomMulCompNetPort ∧
      (hComMulWordProtocol (fun κ => κ + 4)).IsPPT hcomMulPartyPort hcomMulCompNetPort ∧
      (∀ j : Fin 2, (hComMulWordIdealSubs (fun κ => κ + 4) j).IsPPT
        (hcomMulSubPartyPort j) (hcomMulSubBackPort j)) := by
  have hlin : ComputableInPolyTime (fun κ => κ + 4) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 4))
  exact ⟨hComMulHybridWord_isPPT (.const 4),
    hComMulWordProtocol_isPPT (.const 4),
    hComMulWordProtocol_isPPT (.const 0),
    hComMulWordProtocol_isPPT hlin,
    hComMulWordIdealSubs_isPPT hlin⟩

/- Boundary check: the empty `HComMulHybridWordState` encodes to a positive-length word and
round-trips through `hcomMulHybridWordStateDecoder`. -/
private example :
    0 < (encHComMulHybridWordState ({} : HComMulHybridWordState)).length ∧
      hcomMulHybridWordStateDecoder.decode (encHComMulHybridWordState {}) = {} :=
  ⟨by decide, hcomMulHybridWordStateDecoder.decode_enc {}⟩

end Cslib.Crypto.Protocols.UC

end
