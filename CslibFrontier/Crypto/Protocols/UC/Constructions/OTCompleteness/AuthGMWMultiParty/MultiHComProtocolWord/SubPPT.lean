/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.NetPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for Pairwise `fHCom2Word` Subroutines and `multiHybridWrap`

Provides the subroutine-side strict-PPT certificates and multi-session wrapper lifting consumed by
`AuthGMWMultiParty.MultiHComProtocolWord` (#1212):

1. `pairSubWord_isPPT`: each embedded pairwise `fHCom2Word` session `multiHComPairSubsWord n cap e`
   is `Protocol.IsPPT` over `(multiHComSubPartyPort n, hcom2BackPort)`.
2. `sessionRouterWord_exists_linear_cert`: the parallel router
   `sessionRouter C (fun e => multiHComPairSubsWord n cap e κ C)` admits a `PPTCertificate` over
   `sessionIface n` whose per-step reply length and encoded-state growth are both at most
   `256 * ((request q).length + 1)` above the current encoded state.
3. `multiHybridWrapCert`: lifts a `PPTCertificate` for a `MultiHybridProtocol` over `subIface n`
   and `(multiHComPartyPort n, multiHComNetPort n)` to `multiHybridWrap` over `sessionIface n` and
   `(multiHComPartyPort n, multiHComCompNetPort n)` (handling untagged `MultiHComCompNetR` replies,
   unary `WordPort.finDecoder (pairCount n)`, and the `n = 1` / `pairCount 1 = 0` boundary),
   preserving reply-bound-independent (`steady`) growth.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.sessionIface`: `SSP.depSessionInterface` for the
  `pairCount n` statically routed pairwise `fHCom2Word` sessions.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.multiHybridWrapCert`: `PPTCertificate` lifting
  through `multiHybridWrap` onto `multiHComCompNetPort n`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.pairSubWord_isPPT`: strict-PPT certificate for
  each `multiHComPairSubsWord n cap e`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.sessionRouterWord_exists_linear_cert`: linear
  steady-composition certificate for `sessionRouter` over `multiHComPairSubsWord n cap`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.multiHybridWrapCert_growth`: growth equation for
  `multiHybridWrapCert`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.isCostBounded_liftMultiParty`: lifting
  request-cost bounds through `liftMultiParty`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

open Turing.MultiTapeTM Cslib.Probability

/-- Finite-channel word interface exported by `sessionRouter` over the `pairCount n` statically
routed pairwise `fHCom2Word` sessions. -/
abbrev sessionIface (n : ℕ) [NeZero n] :=
  SSP.depSessionInterface fun _ : Fin (pairCount n) =>
    WordInterface.exec (multiHComSubPartyPort n) (multiHComSubNetPort n)

/-! ### Per-session embedded `fHCom2Word` step and certificate -/

private def pairSubStepInput {n : ℕ} (e : Fin (pairCount n)) (i : Fin n) (x : HComInput)
    (s : HCom2WordState) : Option HComOutput × HCom2WordState :=
  match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | some role => s.stepInput role x
  | none => (none, s)

private theorem computable_pairSubStepInput (n : ℕ) [NeZero n] (e : Fin (pairCount n)) :
    ComputableInPolyTime
      (fun p : (Fin n × HComInput) × HCom2WordState => pairSubStepInput e p.1.1 p.1.2 p.2)
      (encProd (multiHComSubPartyPort n).query encHCom2WordState)
      (encProd (multiHComSubPartyPort n).reply encHCom2WordState) := by
  let E := encProd (encProd (encFinEnum (Fin n)) encHComInput) encHCom2WordState
  have htag : ComputableInPolyTime (fun p : (Fin n × HComInput) × HCom2WordState => p.1.1)
      E (encFinEnum (Fin n)) := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  refine htag.finite_cases
    (branch := fun i p => pairSubStepInput e i p.1.2 p.2) fun i => ?_
  dsimp only [pairSubStepInput]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none =>
    exact (ComputableInPolyTime.const none).prod (.snd _ _)
  | some role =>
    have hprep : ComputableInPolyTime
        (fun p : (Fin n × HComInput) × HCom2WordState => ((role, p.1.2), p.2))
        E (encProd hcomPartyPort.query encHCom2WordState) := by
      change ComputableInPolyTime _ E
        (encProd (encProd (encFinEnum (Fin 2)) encHComInput) encHCom2WordState)
      realize_ppt
    exact computable_hcom2Word_stepInput.comp hprep

private theorem length_hcomPartyPort_le_subParty {n : ℕ} [NeZero n] (role : Fin 2) (i : Fin n)
    (x : HComInput) :
    (hcomPartyPort.query (role, x)).length ≤
      ((multiHComSubPartyPort n).query (i, x)).length + 2 := by
  have hr : role.val ≤ 1 := by omega
  change (encProd (encFinEnum (Fin 2)) encHComInput (role, x)).length ≤
    (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length + 2
  enc_len [encFinEnum_fin_apply]

private theorem length_pairSubStepInput_state_le {n : ℕ} [NeZero n] (e : Fin (pairCount n))
    (q : Fin n × HComInput) (s : HCom2WordState) :
    (encHCom2WordState (pairSubStepInput e q.1 q.2 s).2).length ≤
      (encHCom2WordState s).length + 16 * ((multiHComSubPartyPort n).query q).length + 96 := by
  rcases q with ⟨i, x⟩
  dsimp only [pairSubStepInput]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none =>
    dsimp only
    omega
  | some role =>
    have h1 := length_encHCom2WordState_stepInput_le (role, x) s
    have h2 := length_hcomPartyPort_le_subParty role i x
    dsimp only at h1 ⊢
    omega

private theorem length_hcom2_stepInput_reply_le (role : Fin 2) (x : HComInput)
    (s : HCom2WordState) :
    (encSilentOption encHComOutput (s.stepInput role x).1).length ≤
      2 * (encHComInput x).length + 8 := by
  have hu : (encUnit ()).length = 0 := rfl
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepSender]
    split_ifs <;> simp
  | queryCommit id =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepReceiver]
    split_ifs <;>
      enc_len [encHComInput_apply, encHComInput_toSum, encHComOutput_apply, encHComOutput_toSum]
  | queryOpen ids =>
    dsimp only [HCom2WordState.stepInput, HComWordState.stepReceiver]
    cases (s.bank (1 - role)).opened.lookup ids <;> split_ifs <;>
      enc_len [encHComInput_apply, encHComInput_toSum, encHComOutput_apply, encHComOutput_toSum]

private theorem length_hcom2_stepBackdoor_reply_le (bq : HCom2Backdoor) (s : HCom2WordState) :
    (hcom2BackPort.reply (s.stepBackdoor bq).1).length ≤
      2 * (hcom2BackPort.query bq).length + 8 := by
  have hu : (encUnit ()).length = 0 := rfl
  have hcmd : (encHComBackdoor bq.cmd).length ≤ (hcom2BackPort.query bq).length := by
    change (encHComBackdoor bq.cmd).length ≤ (encHCom2Backdoor bq).length
    enc_len [encHCom2Backdoor_apply, encHCom2BackdoorFields]
  change (encSilentOption encHComOutput ((s.bank bq.sender).stepBackdoor bq.cmd).1).length ≤ _
  refine (?_ : _ ≤ 2 * (encHComBackdoor bq.cmd).length + 8).trans (by omega)
  cases bq.cmd with
  | queryCommit id =>
    dsimp only [HComWordState.stepBackdoor]
    split_ifs <;>
      enc_len [encHComBackdoor_apply, encHComBackdoor_toSum, encHComOutput_apply,
        encHComOutput_toSum]
  | queryOpen ids =>
    dsimp only [HComWordState.stepBackdoor]
    cases (s.bank bq.sender).opened.lookup ids <;> dsimp only <;> try split_ifs
    all_goals
      enc_len [encHComBackdoor_apply, encHComBackdoor_toSum, encHComOutput_apply,
        encHComOutput_toSum]
  | deliverCommit _ | deliverOpen _ =>
    dsimp only [HComWordState.stepBackdoor]
    split_ifs <;> simp
  | abort => simp [HComWordState.stepBackdoor]

private theorem length_pairSubStepInput_reply_le {n : ℕ} [NeZero n] (e : Fin (pairCount n))
    (i : Fin n) (x : HComInput) (s : HCom2WordState) :
    ((multiHComSubPartyPort n).reply (pairSubStepInput e i x s).1).length ≤
      2 * ((multiHComSubPartyPort n).query (i, x)).length + 8 := by
  have hx : (encHComInput x).length ≤ ((multiHComSubPartyPort n).query (i, x)).length := by
    change _ ≤ (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length
    enc_len
  dsimp only [pairSubStepInput]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none =>
    change (encSilentOption encHComOutput none).length ≤ _
    simp
  | some role =>
    have h := length_hcom2_stepInput_reply_le role x s
    dsimp only
    change (encSilentOption encHComOutput (s.stepInput role x).1).length ≤ _
    omega

/-- Each embedded pairwise `fHCom2Word` session `multiHComPairSubsWord n cap e` is uniform strict
PPT over `(multiHComSubPartyPort n, hcom2BackPort)`. -/
theorem pairSubWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (e : Fin (pairCount n)) :
    (multiHComPairSubsWord n cap e).IsPPT (multiHComSubPartyPort n) hcom2BackPort := by
  have hpcap := computable_multiHComPairCap n hcap
  let F := (fHCom2Word (multiHComPairCap n cap)).embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  have hF : F.IsPPT (multiHComSubPartyPort n) hcom2BackPort := by
    have hinit : ComputableInPolyTime
        (fun p : ℕ × Finset (Fin n) => HCom2WordState.init (multiHComPairCap n cap p.1))
        (encProd encUnary (encFinite (Finset (Fin n)))) encHCom2WordState := by
      realize_ppt [HCom2WordState.init, HComWordState.init]
    have hinEq : ∀ (q : Fin n × HComInput) (s : F.State),
        (F.onInput q.1 q.2).run s = pure (pairSubStepInput e q.1 q.2 s) := fun ⟨i, x⟩ s => by
      dsimp only [F, IdealFunctionality.embedPair, fHCom2Word, pairSubStepInput, StateT.run]
      cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> rfl
    refine ⟨{
      stateCodec := WordCodec.ofDecoder hcom2WordStateDecoder
      init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
        dsimp only [F, IdealFunctionality.embedPair, fHCom2Word]
        simp only [map_pure]
        rfl
      onInput := IdealFunctionality.wordStep_isPPTOn hcom2WordStateDecoder
        (fun p : (Fin n × HComInput) × HCom2WordState => pairSubStepInput e p.1.1 p.1.2 p.2)
        (fun q : Fin n × HComInput => F.onInput q.1 q.2) hinEq (computable_pairSubStepInput n e)
      onBackdoor := IdealFunctionality.wordStep_isPPTOn hcom2WordStateDecoder
        (fun p => p.2.stepBackdoor p.1) F.onBackdoor (fun _ _ => rfl)
        computable_hcom2Word_stepBackdoor
      normalize := hcom2WordStateDecoder.computableInPolyTime.encoding_comp
      growth := fun req => 16 *
        (((multiHComSubPartyPort n).query
            ((multiHComSubPartyPort n).queryDecoder.decode req)).length +
          (hcom2BackPort.query (hcom2BackPort.queryDecoder.decode req)).length) + 96
      growth_poly := ((PolyBounded.const 16).mul
        ((multiHComSubPartyPort n).queryDecoder.computableInPolyTime.polyBounded_length.add
          hcom2BackPort.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 96)
      preserve_onInput := fun req s res hres => by
        let q := (multiHComSubPartyPort n).queryDecoder.decode req
        rw [hinEq q s] at hres
        have hres' := (congrArg (fun m => res ∈ m.support)
          (ProbComp.eval_pure (pairSubStepInput e q.1 q.2 s))).mp hres
        obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres'
        refine (length_pairSubStepInput_state_le e q s).trans ?_
        dsimp only [q]
        omega
      preserve_onBackdoor := fun req s res hres => by
        simp only [F, IdealFunctionality.embedPair, fHCom2Word, StateT.run,
          ProbComp.eval_pure] at hres
        obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
        refine (length_encHCom2WordState_stepBackdoor_le _ s).trans ?_
        dsimp only
        omega }⟩
  simpa only [multiHComPairSubsWord, F, IdealFunctionality.toProtocol_embedPair] using hF.toProtocol

/-! ### Linear strict-PPT certificate for `sessionRouter` over `multiHComPairSubsWord` -/

private abbrev SubWordTable (n : ℕ) := Fin (pairCount n) → HCom2WordState

private def pairSubRoutedStep {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n))
    (sq : RoutedNetQ n HComInput HCom2Backdoor) (s : HCom2WordState) :
    RoutedNetR HComOutput (Option HComOutput) × HCom2WordState :=
  routedPure C (pairSubStepInput e) (fun bq st => st.stepBackdoor bq) sq s

private theorem handle_pairSubWord_inl {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (i : Fin n) (x : HComInput) (s : HCom2WordState) :
    ((multiHComPairSubsWord n cap e κ C).handle (.inl (i, x))).run s =
      pure (pairSubStepInput e i x s) := by
  dsimp only [multiHComPairSubsWord, Protocol.embedPair, IdealFunctionality.toProtocol,
    fHCom2Word, pairSubStepInput, StateT.run]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => rfl
  | some _ => exact ProbOracleComp.sample_pure _

private theorem handle_corruptRouter_pairSubWord_inl {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n)) (i : Fin n) (x : HComInput)
    (s : HCom2WordState) :
    ((corruptRouter C (multiHComPairSubsWord n cap e κ C)).handle (.inl (i, x))).run s =
      pure (if i ∈ C then (none, s) else pairSubStepInput e i x s) := by
  by_cases hi : i ∈ C
  · simp only [corruptRouter_handle_inl_of_mem C _ hi, hi, ↓reduceIte]
    rfl
  · simp only [corruptRouter_handle_inl_of_notMem C _ hi, hi, ↓reduceIte]
    exact handle_pairSubWord_inl cap κ C e i x s

private theorem handle_corruptRouter_pairSubWord_inr {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n))
    (sq : RoutedNetQ n HComInput HCom2Backdoor) (s : HCom2WordState) :
    ((corruptRouter C (multiHComPairSubsWord n cap e κ C)).handle (.inr sq)).run s =
      pure (pairSubRoutedStep C e sq s) := by
  rcases sq with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have h1 := congrArg (fun m => m.run s)
        (corruptRouter_handle_inr_inl_of_mem C (multiHComPairSubsWord n cap e κ C) hi x)
      refine h1.trans ((StateT.run_map _ _ s).trans ?_)
      simp only [pairSubRoutedStep, routedPure, routeNet, hi, ↓reduceIte]
      exact (congrArg (Functor.map fun p : Option HComOutput × HCom2WordState =>
        ((Sum.inl p.1 : RoutedNetR HComOutput (Option HComOutput)), p.2))
        (handle_pairSubWord_inl cap κ C e i x s)).trans (map_pure _ _)
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi, pairSubRoutedStep, routedPure,
        routeNet, hi, ↓reduceIte]
      rfl
  · refine (StateT.run_map _ _ s).trans ?_
    exact (congrArg (Functor.map fun p : Option HComOutput × HCom2WordState =>
      ((Sum.inr p.1 : RoutedNetR HComOutput (Option HComOutput)), p.2))
      (ProbOracleComp.sample_pure (spec := OracleSpec.empty) (s.stepBackdoor bq))).trans
      (map_pure _ _)

private theorem computable_pairSubRoutedStep (n : ℕ) [NeZero n] (e : Fin (pairCount n)) :
    ComputableInPolyTime
      (fun p : (Finset (Fin n) × HCom2WordState) × RoutedNetQ n HComInput HCom2Backdoor =>
        pairSubRoutedStep p.1.1 e p.2 p.1.2)
      (encProd (encProd (encFinite (Finset (Fin n))) encHCom2WordState)
        (multiHComSubNetPort n).query)
      (encProd (multiHComSubNetPort n).reply encHCom2WordState) := by
  let P := encProd (encFinite (Finset (Fin n))) encHCom2WordState
  let R := encProd (encSum (encSilentOption encHComOutput) (encSilentOption encHComOutput))
    encHCom2WordState
  have hmem : ComputableInPolyTime (fun x : Finset (Fin n) × Fin n => decide (x.2 ∈ x.1))
      (encProd (encFinite (Finset (Fin n))) (encFinEnum (Fin n))) encBool := .of_finite _
  have hIn := computable_pairSubStepInput n e
  let left : Finset (Fin n) × HCom2WordState → Fin n × HComInput →
      RoutedNetR HComOutput (Option HComOutput) × HCom2WordState := fun cs q =>
    if q.1 ∈ cs.1 then
      (.inl (pairSubStepInput e q.1 q.2 cs.2).1, (pairSubStepInput e q.1 q.2 cs.2).2)
    else (.inl none, cs.2)
  let right : Finset (Fin n) × HCom2WordState → HCom2Backdoor →
      RoutedNetR HComOutput (Option HComOutput) × HCom2WordState := fun cs bq =>
    (.inr (cs.2.stepBackdoor bq).1, (cs.2.stepBackdoor bq).2)
  have hL : ComputableInPolyTime (fun p => left p.1 p.2)
      (encProd P (multiHComSubPartyPort n).query) R := by
    have hst := hIn.comp
      ((ComputableInPolyTime.snd P (multiHComSubPartyPort n).query).prod
        ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
    dsimp only [left]
    realize_ppt
  have hR : ComputableInPolyTime (fun p => right p.1 p.2)
      (encProd P hcom2BackPort.query) R := by
    have hst := computable_hcom2Word_stepBackdoor.comp
      ((ComputableInPolyTime.snd P hcom2BackPort.query).prod
        ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
    dsimp only [right]
    realize_ppt
  exact (ComputableInPolyTime.sumElimSnd (left := left) (right := right) hL hR).of_enc_eq
    fun ⟨⟨C, s⟩, sq⟩ => by
      rcases sq with ⟨i, x⟩ | bq
      · dsimp only [pairSubRoutedStep, routedPure, routeNet, left, Sum.elim]
        split_ifs <;> rfl
      · rfl

private theorem length_pairSubRoutedStep_le {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (e : Fin (pairCount n)) (sq : RoutedNetQ n HComInput HCom2Backdoor) (s : HCom2WordState) :
    ((multiHComSubNetPort n).reply (pairSubRoutedStep C e sq s).1).length ≤
        2 * ((multiHComSubNetPort n).query sq).length + 10 ∧
      (encHCom2WordState (pairSubRoutedStep C e sq s).2).length ≤
        (encHCom2WordState s).length + 16 * ((multiHComSubNetPort n).query sq).length + 96 := by
  rcases sq with ⟨i, x⟩ | bq
  · have hq : ((multiHComSubPartyPort n).query (i, x)).length ≤
        ((multiHComSubNetPort n).query (.inl (i, x))).length := by
      change _ ≤ (false :: (multiHComSubPartyPort n).query (i, x)).length
      simp
    dsimp only [pairSubRoutedStep, routedPure, routeNet]
    split_ifs
    · have hr := length_pairSubStepInput_reply_le e i x s
      have hs := length_pairSubStepInput_state_le e (i, x) s
      refine ⟨?_, ?_⟩
      · change (false :: (multiHComSubPartyPort n).reply (pairSubStepInput e i x s).1).length ≤ _
        simp only [List.length_cons]
        omega
      · change (encHCom2WordState (pairSubStepInput e i x s).2).length ≤ _
        dsimp only at hs
        omega
    · refine ⟨?_, ?_⟩
      · change (false :: encSilentOption encHComOutput none).length ≤ _
        simp
      · change (encHCom2WordState s).length ≤ _
        omega
  · have hq : (hcom2BackPort.query bq).length ≤
        ((multiHComSubNetPort n).query (.inr bq)).length := by
      change _ ≤ (true :: hcom2BackPort.query bq).length
      simp
    have hr := length_hcom2_stepBackdoor_reply_le bq s
    have hs := length_encHCom2WordState_stepBackdoor_le bq s
    refine ⟨?_, ?_⟩
    · change (true :: hcom2BackPort.reply (s.stepBackdoor bq).1).length ≤ _
      simp only [List.length_cons]
      omega
    · change (encHCom2WordState (s.stepBackdoor bq).2).length ≤ _
      omega

private theorem sessionRouterWord_handle_eq_pure {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n))
    (sq : (Fin n × HComInput) ⊕ RoutedNetQ n HComInput HCom2Backdoor)
    (hm : SubWordTable n) :
    match sq with
    | .inl (i, x) =>
      ((sessionRouter C fun e' => multiHComPairSubsWord n cap e' κ C).handle
          ⟨e, .inl (i, x)⟩).run hm =
        let r := if i ∈ C then (none, hm e) else pairSubStepInput e i x (hm e)
        pure (r.1, Function.update hm e r.2)
    | .inr rq =>
      ((sessionRouter C fun e' => multiHComPairSubsWord n cap e' κ C).handle
          ⟨e, .inr rq⟩).run hm =
        let r := pairSubRoutedStep C e rq (hm e)
        pure (r.1, Function.update hm e r.2) := by
  let M := fun e' => corruptRouter C (multiHComPairSubsWord n cap e' κ C)
  rcases sq with ⟨i, x⟩ | rq
  · refine (SSP.parFinDep_handle M e (.inl (i, x)) hm).trans ?_
    exact (congrArg (Functor.map fun y : Option HComOutput × HCom2WordState =>
      (y.1, Function.update hm e y.2))
      (handle_corruptRouter_pairSubWord_inl cap κ C e i x (hm e))).trans (map_pure _ _)
  · refine (SSP.parFinDep_handle M e (.inr rq) hm).trans ?_
    exact (congrArg (Functor.map fun y : RoutedNetR HComOutput (Option HComOutput) ×
      HCom2WordState => (y.1, Function.update hm e y.2))
      (handle_corruptRouter_pairSubWord_inr cap κ C e rq (hm e))).trans (map_pure _ _)

private theorem eq_of_mem_lowerEmpty_eq_pure {α : Type} {lim : ℕ}
    {prog : ProbOracleComp OracleSpec.empty α} {a y : α} (hEq : prog = pure a)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim prog)) :
    y = a := by
  rw [hEq, ProbOracleComp.lowerWith_pure] at hy
  exact OracleComp.eq_of_mem_supportWith_pure hy

private theorem runWith_map_lowerEmpty_eq_pure {α β S : Type} {lim : ℕ}
    (h : WordInterface.empty.Channel × List Bool → StateT S PMF (List Bool)) (s : S)
    (f : α → β) {prog : ProbOracleComp OracleSpec.empty α} {a : α} (hEq : prog = pure a) :
    ProbOracleComp.runWith h (pure (f a)) s =
      ProbOracleComp.runWith h
        (f <$> ProbOracleComp.lowerWith WordInterface.empty lim prog) s := by
  rw [hEq, ProbOracleComp.lowerWith_pure, map_pure]

private theorem sessionRouterWord_step_bounds {n : ℕ} [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n)
    (q : (_ : Fin (pairCount n)) × ((Fin n × HComInput) ⊕ RoutedNetQ n HComInput HCom2Backdoor))
    (hm : SubWordTable n) (y : _ × SubWordTable n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((sessionRouter p.corrupted fun e =>
          multiHComPairSubsWord n cap e p.secParam p.corrupted).handle q).run hm))) :
    ((sessionIface n).reply q y.1).length ≤
        (encFinFn (pairCount n) encHCom2WordState hm).length +
          256 * (((sessionIface n).request q).length + 1) ∧
      (encFinFn (pairCount n) encHCom2WordState y.2).length ≤
        (encFinFn (pairCount n) encHCom2WordState hm).length +
          256 * (((sessionIface n).request q).length + 1) := by
  rcases q with ⟨e, ⟨i, x⟩ | rq⟩
  · have hEq := sessionRouterWord_handle_eq_pure cap p.secParam p.corrupted e (.inl (i, x)) hm
    obtain rfl := eq_of_mem_lowerEmpty_eq_pure hEq hy
    change ((multiHComSubPartyPort n).reply _).length ≤ _ +
        256 * (((multiHComSubPartyPort n).query (i, x)).length + 1) ∧
      (encFinFn (pairCount n) encHCom2WordState _).length ≤ _ +
        256 * (((multiHComSubPartyPort n).query (i, x)).length + 1)
    by_cases hi : i ∈ p.corrupted
    · simp only [hi, ↓reduceIte, Function.update_eq_self]
      refine ⟨?_, Nat.le_add_right _ _⟩
      change (encSilentOption encHComOutput none).length ≤ _
      simp
    · simp only [hi, ↓reduceIte]
      have hr := length_pairSubStepInput_reply_le e i x (hm e)
      have hs := length_pairSubStepInput_state_le e (i, x) (hm e)
      have hu := length_encFinFn_update_le encHCom2WordState hm e _
        (δ := 16 * ((multiHComSubPartyPort n).query (i, x)).length + 96) (by omega)
      dsimp only at hu
      exact ⟨by omega, by omega⟩
  · have hEq := sessionRouterWord_handle_eq_pure cap p.secParam p.corrupted e (.inr rq) hm
    obtain rfl := eq_of_mem_lowerEmpty_eq_pure hEq hy
    obtain ⟨hr, hs⟩ := length_pairSubRoutedStep_le p.corrupted e rq (hm e)
    have hu := length_encFinFn_update_le encHCom2WordState hm e _
      (δ := 16 * ((multiHComSubNetPort n).query rq).length + 96) (by omega)
    change ((multiHComSubNetPort n).reply _).length ≤ _ +
        256 * (((multiHComSubNetPort n).query rq).length + 1) ∧
      (encFinFn (pairCount n) encHCom2WordState _).length ≤ _ +
        256 * (((multiHComSubNetPort n).query rq).length + 1)
    dsimp only
    exact ⟨by omega, by omega⟩

private theorem computable_sessionRouter_branch (n : ℕ) [NeZero n] {Q R : Type}
    (port : WordPort Q R) (e : Fin (pairCount n))
    (step : Finset (Fin n) → Q → HCom2WordState → R × HCom2WordState)
    (hstep : ComputableInPolyTime
      (fun p : (Finset (Fin n) × HCom2WordState) × Q => step p.1.1 p.2 p.1.2)
      (encProd (encProd (encFinite (Finset (Fin n))) encHCom2WordState) port.query)
      (encProd port.reply encHCom2WordState)) :
    let dec := finFnDecoder (pairCount n) hcom2WordStateDecoder
    ComputableInPolyTime
      (fun x : PPTParam n × ((sessionIface n).Channel × List Bool) × List Bool =>
        let q := port.queryDecoder.decode x.2.1.2
        let hm := dec.decode x.2.2
        let r := step x.1.corrupted q (hm e)
        (port.reply r.1, encFinFn (pairCount n) encHCom2WordState (Function.update hm e r.2)))
      (encHandlerCall (encPPTParam n) (encFinite (sessionIface n).Channel) encBits)
      (encProd encBits encBits) := by
  intro dec
  let E := encHandlerCall (encPPTParam n) (encFinite (sessionIface n).Channel) encBits
  have hdecS : ComputableInPolyTime
      (fun x : PPTParam n × ((sessionIface n).Channel × List Bool) × List Bool => dec.decode x.2.2)
      E (encFinFn (pairCount n) encHCom2WordState) :=
    dec.computableInPolyTime.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hdecQ : ComputableInPolyTime
      (fun x : PPTParam n × ((sessionIface n).Channel × List Bool) × List Bool =>
        port.queryDecoder.decode x.2.1.2) E port.query :=
    port.queryDecoder.computableInPolyTime.comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
  have hC : ComputableInPolyTime
      (fun x : PPTParam n × ((sessionIface n).Channel × List Bool) × List Bool => x.1.corrupted)
      E (encFinite (Finset (Fin n))) := by
    unfold E encHandlerCall
    realize_ppt
  have hcur := (ComputableInPolyTime.finFn_apply encHCom2WordState e).comp hdecS
  have hr := hstep.comp ((hC.prod hcur).prod hdecQ)
  have hrep := ((ComputableInPolyTime.fst port.reply encHCom2WordState).comp hr).encoding_comp
  have hupd := (computable_finFn_update hdecS (.const e)
    ((ComputableInPolyTime.snd port.reply encHCom2WordState).comp hr)).encoding_comp
  exact hrep.prod hupd

private theorem sessionRouterWord_handle_ppt (n : ℕ) [NeZero n] (cap : ℕ → ℕ) :
    let dec := finFnDecoder (pairCount n) hcom2WordStateDecoder
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite (sessionIface n).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle
        (fun κ C => sessionRouter C fun e => multiHComPairSubsWord n cap e κ C)
        WordInterface.empty (sessionIface n) (fun _ _ => WordCodec.ofDecoder dec)
        x.1 x.2.1 x.2.2) := by
  intro dec
  let iJ := sessionIface n
  have htag : ComputableInPolyTime
      (fun x : PPTParam n × (iJ.Channel × List Bool) × List Bool => x.2.1.1)
      (encHandlerCall (encPPTParam n) (encFinite iJ.Channel) encBits) (encFinite iJ.Channel) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  refine IsOraclePPTOn.finite_cases htag
    (branch := fun ch x => wordHandle
      (fun κ C => sessionRouter C fun e => multiHComPairSubsWord n cap e κ C)
      WordInterface.empty iJ (fun _ _ => WordCodec.ofDecoder dec) x.1 (ch, x.2.1.2) x.2.2) ?_
  rintro ⟨e, ⟨⟩ | ⟨⟩⟩
  · have hmem : ComputableInPolyTime (fun x : Finset (Fin n) × Fin n => decide (x.2 ∈ x.1))
        (encProd (encFinite (Finset (Fin n))) (encFinEnum (Fin n))) encBool := .of_finite _
    have hIn := computable_pairSubStepInput n e
    have hstep : ComputableInPolyTime
        (fun p : (Finset (Fin n) × HCom2WordState) × (Fin n × HComInput) =>
          if p.2.1 ∈ p.1.1 then (none, p.1.2) else pairSubStepInput e p.2.1 p.2.2 p.1.2)
        (encProd (encProd (encFinite (Finset (Fin n))) encHCom2WordState)
          (multiHComSubPartyPort n).query)
        (encProd (multiHComSubPartyPort n).reply encHCom2WordState) := by
      realize_ppt
    refine (computable_sessionRouter_branch n (multiHComSubPartyPort n) e
      (fun C q s => if q.1 ∈ C then (none, s) else pairSubStepInput e q.1 q.2 s)
      hstep).isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ h s =>
      runWith_map_lowerEmpty_eq_pure h s
        (fun r : Option HComOutput × SubWordTable n =>
          ((multiHComSubPartyPort n).reply r.1, encFinFn (pairCount n) encHCom2WordState r.2))
        (sessionRouterWord_handle_eq_pure cap p.secParam p.corrupted e
          (.inl ((multiHComSubPartyPort n).queryDecoder.decode w)) (dec.decode sw))
  · refine (computable_sessionRouter_branch n (multiHComSubNetPort n) e
      (fun C rq s => pairSubRoutedStep C e rq s)
      (computable_pairSubRoutedStep n e)).isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ h s =>
      runWith_map_lowerEmpty_eq_pure h s
        (fun r : RoutedNetR HComOutput (Option HComOutput) × SubWordTable n =>
          ((multiHComSubNetPort n).reply r.1, encFinFn (pairCount n) encHCom2WordState r.2))
        (sessionRouterWord_handle_eq_pure cap p.secParam p.corrupted e
          (.inr ((multiHComSubNetPort n).queryDecoder.decode w)) (dec.decode sw))

/-- The parallel `sessionRouter` over `multiHComPairSubsWord n cap` admits a `PPTCertificate` with
linear per-step reply length and encoded-state growth at constant rate `256` (valid for all `n ≥ 1`,
including `n = 1` where `pairCount 1 = 0`). -/
theorem sessionRouterWord_exists_linear_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ d : PPTCertificate
        (fun κ C => sessionRouter C fun e => multiHComPairSubsWord n cap e κ C)
        WordInterface.empty (sessionIface n),
      ∀ (p : PPTParam n) q s y,
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((sessionRouter p.corrupted fun e =>
              multiHComPairSubsWord n cap e p.secParam p.corrupted).handle q).run s)) →
        ((sessionIface n).reply q y.1).length ≤
            ((d.codec p.secParam p.corrupted).enc s).length +
              256 * (((sessionIface n).request q).length + 1) ∧
          ((d.codec p.secParam p.corrupted).enc y.2).length ≤
            ((d.codec p.secParam p.corrupted).enc s).length +
              256 * (((sessionIface n).request q).length + 1) := by
  let dec := finFnDecoder (pairCount n) hcom2WordStateDecoder
  have hpcap := computable_multiHComPairCap n hcap
  have hinit : ComputableInPolyTime
      (fun p : PPTParam n => fun _ : Fin (pairCount n) =>
        HCom2WordState.init (multiHComPairCap n cap p.secParam))
      (encPPTParam n) (encFinFn (pairCount n) encHCom2WordState) :=
    ComputableInPolyTime.finFn fun _ => by
      realize_ppt [HCom2WordState.init, HComWordState.init]
  let g : PPTParam n → List Bool → ℕ := fun _ w =>
    256 * (((multiHComSubPartyPort n).query
        ((multiHComSubPartyPort n).queryDecoder.decode w)).length +
      ((multiHComSubNetPort n).query
        ((multiHComSubNetPort n).queryDecoder.decode w)).length + 1)
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder dec
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun p => by
      have hpi : (sessionRouter p.corrupted fun e =>
          multiHComPairSubsWord n cap e p.secParam p.corrupted).init.eval =
          PMF.pure (fun _ => HCom2WordState.init (multiHComPairCap n cap p.secParam)) :=
        ProbComp.eval_pi_pure _
      simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, hpi]
      exact (PMF.pure_map (encFinFn (pairCount n) encHCom2WordState) _).symm
    handle := sessionRouterWord_handle_ppt n cap
    normalize := WordCodec.computable_normalize_ofDecoder dec
    growth := g
    growth_poly := (PolyBounded.const 256).mul
      ((((multiHComSubPartyPort n).queryDecoder.computableInPolyTime.polyBounded_length.add
          (multiHComSubNetPort n).queryDecoder.computableInPolyTime.polyBounded_length).comp
          (g := Prod.snd)
          (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length).add (.const 1))
    preserve := fun p req s res hres => by
      dsimp only [wordHandle] at hres
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      let s0 : SubWordTable n := s
      have hb := (sessionRouterWord_step_bounds cap p
        ((sessionIface n).decodeQuery req.1 req.2)
        (dec.decode (encFinFn (pairCount n) encHCom2WordState s0)) y hy).2
      rw [dec.decode_enc] at hb
      rcases req with ⟨⟨e, ⟨⟩ | ⟨⟩⟩, w⟩ <;>
        · refine hb.trans ?_
          dsimp only [s0, g, sessionIface, SSP.depSessionInterface, WordInterface.exec,
            WordInterface.sum, WordInterface.net, Sum.elim]
          omega },
    fun p q s y hy => sessionRouterWord_step_bounds cap p q s y hy⟩

/-! ### Lifting `PPTCertificate` through `multiHybridWrap` onto `multiHComCompNetPort` -/

private noncomputable def liftSubPortMap (n : ℕ) [NeZero n] :
    WordInterface.PortMap (subIface n) (sessionIface n) where
  queryMap c := ⟨c.session, .inl (c.party, c.input)⟩
  replyBack _ r := r
  channelMap j := ⟨j, .inl ()⟩
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_liftSubPortMap {n : ℕ} [NeZero n] {α : Type}
    (prog : ProbOracleComp (MultiHComSubSpec n) α) :
    (liftSubPortMap n).adapt prog =
      liftMultiParty (NQ := RoutedNetQ n HComInput HCom2Backdoor)
        (NR := RoutedNetR HComOutput (Option HComOutput)) prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr _ => id_map _)

private theorem certifiedStep_wrap_subNet {n : ℕ} [NeZero n]
    {ρ : MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput}
    (cert : PPTCertificate ρ (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)))
    (hm : 0 < pairCount n) :
    letI : NeZero (pairCount n) := ⟨Nat.ne_of_gt hm⟩
    let iOut := WordInterface.protocol (multiHComPartyPort n) (multiHComCompNetPort n)
    CertifiedStep cert (sessionIface n) (chOut := iOut.Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p _ w state =>
        let e := (WordPort.finDecoder (pairCount n)).decode (undelimit w.tail)
        let sq := (multiHComSubNetPort n).queryDecoder.decode (dropDelimited w.tail)
        (fun r => (true :: (multiHComSubNetPort n).reply r,
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith (sessionIface n) p.replyBound
            (ProbOracleComp.query
              (spec := hetSessionSpec n (fun _ => HComInput) (fun _ => HComOutput)
                (fun _ => RoutedNetQ n HComInput HCom2Backdoor)
                (fun _ => RoutedNetR HComOutput (Option HComOutput))) ⟨e, .inr sq⟩)) := by
  let : NeZero (pairCount n) := ⟨Nat.ne_of_gt hm⟩
  intro iOut
  let iIn := sessionIface n
  have hfin := (WordPort.finDecoder (pairCount n)).computableInPolyTime
  have hsubQ := (multiHComSubNetPort n).queryDecoder.computableInPolyTime.encoding_comp
  have hnorm := cert.normalize
  refine ⟨?_, fun p _ w s res hres => ?_⟩
  · refine IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
      (tagEncoding := encFinEnum (Fin (pairCount n)))
      (tag := fun x : PPTParam n × (iOut.Channel × List Bool) × List Bool =>
        (WordPort.finDecoder (pairCount n)).decode (undelimit x.2.1.2.tail))
      (branch := fun e x =>
        let sq := (multiHComSubNetPort n).queryDecoder.decode (dropDelimited x.2.1.2.tail)
        (fun r => (true :: (multiHComSubNetPort n).reply r,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query
              (spec := hetSessionSpec n (fun _ => HComInput) (fun _ => HComOutput)
                (fun _ => RoutedNetQ n HComInput HCom2Backdoor)
                (fun _ => RoutedNetR HComOutput (Option HComOutput))) ⟨e, .inr sq⟩))
      (by
        unfold encHandlerCall
        realize_ppt) fun e => ?_
    have hq := iIn.isOraclePPTOn_lowerWith_query
      (input := encHandlerCall (encPPTParam n) (encFinite iOut.Channel) encBits)
      (query := fun x =>
        ⟨e, .inr ((multiHComSubNetPort n).queryDecoder.decode (dropDelimited x.2.1.2.tail))⟩)
      (limit := fun x => x.1.replyBound)
      (.const (⟨e, .inr ()⟩ : iIn.Channel))
      (by
        change ComputableInPolyTime
          (fun x : PPTParam n × (iOut.Channel × List Bool) × List Bool =>
            (multiHComSubNetPort n).query
              ((multiHComSubNetPort n).queryDecoder.decode (dropDelimited x.2.1.2.tail))) _ _
        unfold encHandlerCall
        realize_ppt)
      (by
        unfold encHandlerCall
        realize_ppt)
    have hst := hnorm.comp
      (g := fun z : (PPTParam n × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        (z.1.1, z.1.2.2))
      (encIn := encProd (encHandlerCall (encPPTParam n) (encFinite iOut.Channel) encBits) encBits)
      (by
        unfold encHandlerCall
        realize_ppt)
    exact (hq.map_with (f := fun x repW =>
        (true :: repW,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
      (by
        unfold encHandlerCall
        realize_ppt)).congr fun _ _ _ _ => by
        simp only [Functor.map_map]
        rfl
  · obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    rw [(cert.codec p.secParam p.corrupted).decode_enc]
    exact Nat.le_add_right _ _

private theorem wrap_outer_lower_eq {n : ℕ} [NeZero n]
    {ρ : MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput}
    (cert : PPTCertificate ρ (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)))
    (p : PPTParam n) (q : MultiHComNetQ n) (st : List Bool) :
    let iOut := WordInterface.protocol (multiHComPartyPort n) (multiHComCompNetPort n)
    ((fun result => (iOut.reply (.inr (.outer q)) result.1,
        (cert.codec p.secParam p.corrupted).enc result.2)) <$>
      ProbOracleComp.lowerWith (sessionIface n) p.replyBound
        (((multiHybridWrap (ρ p.secParam p.corrupted)).handle (.inr (.outer q))).run
          ((cert.codec p.secParam p.corrupted).decode st))) =
    ((fun out : List Bool × List Bool => (false :: out.1, out.2)) <$>
      (fun result => ((multiHComNetPort n).reply result.1,
          (cert.codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith (sessionIface n) p.replyBound
          ((liftSubPortMap n).adapt (((ρ p.secParam p.corrupted).handle (.inr q)).run
            ((cert.codec p.secParam p.corrupted).decode st)))) := by
  intro iOut
  let s0 := (cert.codec p.secParam p.corrupted).decode st
  let fOut : MultiHComCompNetR × (ρ p.secParam p.corrupted).State → List Bool × List Bool :=
    fun r => (iOut.reply (.inr (.outer q)) r.1, (cert.codec p.secParam p.corrupted).enc r.2)
  have h1 := (congrArg (ProbOracleComp.lowerWith (sessionIface n) p.replyBound)
    (multiHybridWrap_handle_inr_outer (NQ := RoutedNetQ n HComInput HCom2Backdoor)
      (NR := RoutedNetR HComOutput (Option HComOutput))
      (ρ p.secParam p.corrupted) q s0)).trans
    (ProbOracleComp.simulate_map ((sessionIface n).lowerQuery p.replyBound)
      (fun y : MultiHComNetR × (ρ p.secParam p.corrupted).State =>
        ((Sum.inl y.1 : MultiHComCompNetR), y.2))
      (liftMultiParty (((ρ p.secParam p.corrupted).handle (.inr q)).run s0)))
  refine (congrArg (Functor.map fOut) h1).trans ?_
  dsimp only [ProbOracleComp.lowerWith]
  rw [adapt_liftSubPortMap, Functor.map_map, Functor.map_map]
  rfl

private theorem certifiedStep_wrap_net {n : ℕ} [NeZero n]
    {ρ : MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput}
    (cert : PPTCertificate ρ (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n))) :
    let iOut := WordInterface.protocol (multiHComPartyPort n) (multiHComCompNetPort n)
    CertifiedStep cert (sessionIface n) (chOut := iOut.Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p _ w state =>
        wordHandle (fun κ C => multiHybridWrap (ρ κ C))
          (sessionIface n) iOut cert.codec p (.inr (), w) state) := by
  intro iOut
  let g (p : PPTParam n) (w : List Bool) : ℕ := cert.growth p w + cert.growth p w.tail
  have houter := (CertifiedStep.adapt (chOut := iOut.Channel) (g := g) cert (liftSubPortMap n) id
    ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
    (fun p _ w => List.length_take_le p.replyBound w) (.inr ()) List.tail
    ComputableInPolyTime.bitsTail (fun _ _ => Nat.le_add_left _ _)).tagReply false
  by_cases hm : 0 < pairCount n
  · refine (CertifiedStep.condHead (certifiedStep_wrap_subNet cert hm) houter).congr
      fun p _ w state => ?_
    let : NeZero (pairCount n) := ⟨Nat.ne_of_gt hm⟩
    have hdec : iOut.decodeQuery (.inr ()) w =
        .inr (if w.headD false then
          .sub ((WordPort.finDecoder (pairCount n)).decode (undelimit w.tail))
            ((multiHComSubNetPort n).queryDecoder.decode (dropDelimited w.tail))
        else .outer ((multiHComNetQDecoder n).decode w.tail)) := by
      dsimp only [iOut, WordInterface.protocol, WordInterface.sum, WordInterface.net,
        multiHComCompNetPort, WordPort.ofDecoder, multiHComCompNetQDecoder, Decoder.mapEquiv,
        Decoder.map, multiHComCompNetQEquiv, Equiv.coe_fn_symm_mk]
      simp only [dite_eq_left hm, Decoder.sum, Decoder.pair]
      cases w.headD false <;> rfl
    dsimp only [wordHandle]
    rw [hdec]
    cases hw : w.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact wrap_outer_lower_eq cert p _ state
    · simp only [↓reduceIte, ProbOracleComp.lowerWith]
      rfl
  · refine houter.congr fun p _ w state => ?_
    have hdec : iOut.decodeQuery (.inr ()) w =
        .inr (.outer ((multiHComNetQDecoder n).decode w.tail)) := by
      dsimp only [iOut, WordInterface.protocol, WordInterface.sum, WordInterface.net,
        multiHComCompNetPort, WordPort.ofDecoder, multiHComCompNetQDecoder, Decoder.mapEquiv,
        Decoder.map, multiHComCompNetQEquiv, Equiv.coe_fn_symm_mk]
      simp only [dite_eq_right hm]
    dsimp only [wordHandle]
    rw [hdec]
    exact wrap_outer_lower_eq cert p _ state

private theorem certifiedStep_wrap {n : ℕ} [NeZero n]
    {ρ : MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput}
    (cert : PPTCertificate ρ (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n))) :
    let iOut := WordInterface.protocol (multiHComPartyPort n) (multiHComCompNetPort n)
    CertifiedStep cert (sessionIface n) (chOut := iOut.Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p ch w state =>
        wordHandle (fun κ C => multiHybridWrap (ρ κ C))
          (sessionIface n) iOut cert.codec p (ch, w) state) := by
  intro iOut
  refine CertifiedStep.byChannel fun ch => ?_
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · have hparty := CertifiedStep.adapt (chOut := iOut.Channel)
      (g := fun p w => cert.growth p w + cert.growth p w.tail)
      cert (liftSubPortMap n) id ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
      (fun p _ w => List.length_take_le p.replyBound w) (.inl ()) id ComputableInPolyTime.id'
      (fun _ _ => Nat.le_add_right _ _)
    exact hparty.congr fun _ _ _ _ => by
      dsimp only [wordHandle]
      rw [adapt_liftSubPortMap]
      rfl
  · exact certifiedStep_wrap_net cert

/-- Lift a `PPTCertificate` for `ρ` over `subIface n` and
`(multiHComPartyPort n, multiHComNetPort n)` through `multiHybridWrap` onto
`sessionIface n` and `(multiHComPartyPort n, multiHComCompNetPort n)`. -/
@[expose] noncomputable def multiHybridWrapCert {n : ℕ} [NeZero n]
    {ρ : MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput}
    (cert : PPTCertificate ρ (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n))) :
    PPTCertificate (fun κ C => multiHybridWrap (ρ κ C)) (sessionIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComCompNetPort n)) where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth p w := cert.growth p w + cert.growth p w.tail
  growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
  handle := by exact (certifiedStep_wrap cert).ppt
  preserve p req s res hres := by exact (certifiedStep_wrap cert).preserve p req.1 req.2 s res hres

/-- `multiHybridWrapCert` adds the tail-request growth of `cert` without introducing dependence on
`PPTParam.replyBound`. -/
theorem multiHybridWrapCert_growth {n : ℕ} [NeZero n]
    {ρ : MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput}
    (cert : PPTCertificate ρ (subIface n)
      (WordInterface.protocol (multiHComPartyPort n) (multiHComNetPort n)))
    (p : PPTParam n) (w : List Bool) :
    (multiHybridWrapCert cert).growth p w = cert.growth p w + cert.growth p w.tail := rfl

/-- Lifting a `MultiHComSubSpec n` computation through `liftMultiParty` preserves request-cost
bounds into `sessionIface n`. -/
theorem isCostBounded_liftMultiParty {n : ℕ} [NeZero n] {α : Type}
    {prog : ProbOracleComp (MultiHComSubSpec n) α} {B : ℕ}
    (hp : prog.IsCostBounded
      (Sum.elim (fun _ => 0) fun c =>
        ((multiHComSubPartyPort n).query (c.party, c.input)).length + 1) B) :
    (liftMultiParty (NQ := RoutedNetQ n HComInput HCom2Backdoor)
      (NR := RoutedNetR HComOutput (Option HComOutput)) prog).IsCostBounded
      (sessionIface n).requestCost B := by
  induction hp with
  | pure a k => exact .pure a k
  | liftBind q cont k _ ih =>
    cases q with
    | inl m => exact OracleComp.IsCostBounded.liftBind (Sum.inl m) _ k ih
    | inr c =>
      exact OracleComp.IsCostBounded.liftBind (cost := (sessionIface n).requestCost)
        (Sum.inr (Sigma.mk c.session (Sum.inl (c.party, c.input)))) _ k ih

end Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

end
