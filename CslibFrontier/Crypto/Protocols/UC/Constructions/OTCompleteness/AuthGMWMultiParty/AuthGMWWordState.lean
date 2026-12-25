/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Bounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.NetPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.SubPPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-State Counterparts and Uniform Strict-PPT Certificates for `n`-Party Authenticated GMW

Umbrella module supplying association-list word-state counterparts, exact UC execution
equivalences, certified binary word ports, and uniform strict-PPT certificates for both the
`n`-party ideal functionality `fAuthGMW n cap` and the `n`-party hybrid/composed protocol
`authGMWProtocol n cap` over `(fMultiHComWord n, pairwise fHComMulWord)` (#1212).

Publicly re-exported modules:
* `UC.Functionality.AuthGMW.WordState`: `fAuthGMWWord`, `eval_exec_fAuthGMWWord_eq`, and
  `fAuthGMWWord_isPPT` (reusing `authGMWPartyPort n` and `authGMWBackPort n`).
* `AuthGMWWordState.Ports`: `encAuthGMWSyncKind`, `encAuthGMWSyncKey`, `encAuthGMWNetQ`,
  `encAuthGMWNetR`, `authGMWNetPort`, `authGMWPairPartyPort`, `authGMWSubPartyPort`,
  `authGMWSubBackPort`, `authGMWSubNetPort`, `authGMWCompNetPort` (via `WordPort.hetMultiNet`),
  `authGMWRealNetPort`, and `length_authGMWNetPort_reply_le`.
* `AuthGMWWordState.Hybrid`: grouped word states (`AuthGMWWordState.{WireState,SacState,OpenState,
  PartyState,PubState,HybridState}`), `authGMWSubFamilyWord`, `authGMWHybridWord`, and
  `authGMWWordProtocol`.
* `AuthGMWWordState.HybridEquiv`: `AuthGMWWordState.map_netHandleWord`,
  `eval_exec_composeHetFamily_authGMWHybridWord_eq`, `eval_exec_authGMWSubFamilyWord_eq`, and
  `eval_exec_authGMWWordProtocol_eq`.

Internal oracle-PPT, subroutine-combinator, and growth/cost-bound submodules (`NetPPT`, `SubPPT`,
`Bounds`, together with `StateCodec` via their public imports) are imported privately.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWSubFamilyWord_isPPT`: uniform strict-PPT certificate
  (`Protocol.IsPPT`) for every subroutine session `j : Fin (pairCount n + 1)` of
  `authGMWSubFamilyWord n cap`.
* `Cslib.Crypto.Protocols.UC.authGMWHybridWord_isPPT`: uniform strict-PPT certificate
  (`HetMultiHybridProtocol.IsPPT`) for `authGMWHybridWord n cap` over
  `(authGMWPartyPort n, authGMWNetPort n, authGMWSubPartyPort n)`.
* `Cslib.Crypto.Protocols.UC.authGMWWordProtocol_isPPT`: uniform strict-PPT certificate
  (`Protocol.IsPPT`) for `authGMWWordProtocol n cap` over
  `(authGMWPartyPort n, authGMWCompNetPort n)`.

## Scope and guarantees

1. **Fixed party count `n ≥ 1`:** all strict-PPT certificates hold for every fixed `n : ℕ` with
   `[NeZero n]` (including `n = 1`, where `pairCount 1 = 0`, and `n = 2`, where `pairCount 2 = 1`)
   and every `cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`. The
   party count `n` is a constant, not a function of `κ`. At `n = 0`, `Fin 0 × AuthGMWInput 0` and
   `MultiHComBackdoor 0` are empty so no total word port exists, while all `eval_exec_*`
   equivalences still hold.
2. **Steady budget-local composition:** `authGMWHybridWord`'s additive encoded-state growth depends
   only on the decoded request length and `n` (never on `PPTParam.replyBound` or the current state),
   and its per-activation request cost is bounded solely by `n`, `κ`, and `cap κ` (via
   `PartyState.wireCmdAt`'s `inBounds` filter, even on off-image decoded states). Thus
   `authGMWWordProtocol_isPPT` composes via `PPTCertificate.hetMultiHybridWrap` and
   `PPTCertificate.isPPT_comp_of_steady_budget` against the polynomial-growth `parFinDepCert`
   certificate for `hetSessionRouter` built from `fMultiHComWord_isPPT` and
   `fHComMulWord_exists_linear_cert`.
3. **Model boundary:** only the word-state ideal functionality, protocol, and subroutine family are
   certified here; no word-state simulator or `Computational.EmulatesOn` theorem is proved in this
   module. `authGMWWordProtocol` preserves the intermediate idealizations documented in
   `AuthGMWProtocol.lean` (monolithic synchronous `finalizeWire`, `C.Nonempty`-gated `abort`, direct
   `C`-branching, implicit relay of `owner`'s `mpGMWPairLinIn` check, and shared `pub` sync and
   `openReady` transcript) in this library's static-corruption, pull-based word-port UC model. No
   equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability AuthGMWWordState

/-! ### Strict-PPT certificate for `authGMWHybridWord` -/

private theorem authGMWHybridWordCert_handle (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    let iE := WordInterface.protocol (authGMWPartyPort n) (authGMWNetPort n)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (authGMWHybridWord n cap) (subIface n) iE
        (fun _ _ => WordCodec.ofDecoder (hybridStateDecoder n)) x.1 x.2.1 x.2.2) := by
  intro iE
  let E := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hsd := (hybridStateDecoder n).computableInPolyTime
  have hpd := (authGMWPartyPort n).queryDecoder.computableInPolyTime
  have hnd := (authGMWNetPort n).queryDecoder.computableInPolyTime
  have hencS : ComputableInPolyTime (encHybridState n) (encHybridState n) encBits :=
    .of_eq fun _ => rfl
  have hencPR : ComputableInPolyTime (authGMWPartyPort n).reply
      (authGMWPartyPort n).reply encBits := .of_eq fun _ => rfl
  have hencNR : ComputableInPolyTime (authGMWNetPort n).reply
      (authGMWNetPort n).reply encBits := .of_eq fun _ => rfl
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (authGMWHybridWord n cap) (subIface n) iE
      (fun _ _ => WordCodec.ofDecoder (hybridStateDecoder n)) x.1 (ch, x.2.1.2) x.2.2)
    (by unfold encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · have hstep := computable_partyStepInput n
    have hf : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
          let q := (authGMWPartyPort n).queryDecoder.decode x.2.1.2
          let st := (hybridStateDecoder n).decode x.2.2
          if q.1 ∈ x.1.corrupted then
            ((authGMWPartyPort n).reply none, encHybridState n st)
          else
            let r := (st.party q.1).stepInput (cap x.1.secParam) q.1 q.2
            ((authGMWPartyPort n).reply r.1, encHybridState n (st.updParty q.1 r.2)))
        E (encProd encBits encBits) := by
      unfold E encHandlerCall; realize_ppt
    refine hf.isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => ?_
    dsimp only [wordHandle, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordCodec.ofDecoder, authGMWHybridWord, StateT.run]
    split_ifs <;> simp only [ProbOracleComp.lowerWith_pure, map_pure] <;> rfl
  · have hprep : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
          ((x.1, (hybridStateDecoder n).decode x.2.2),
            (authGMWNetPort n).queryDecoder.decode x.2.1.2))
        E (encProd (encProd (encPPTParam n) (encHybridState n)) (authGMWNetPort n).query) := by
      unfold E encHandlerCall; realize_ppt
    exact (((oppt_netHandleWord n hcap).preprocess hprep).map
      ((hencNR.comp (.fst _ _)).prod (hencS.comp (.snd _ _)))).congr fun _ _ _ _ => rfl

private theorem authGMWHybridWordCert_preserve (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n)
    (req : (WordInterface.protocol (authGMWPartyPort n) (authGMWNetPort n)).Channel × List Bool)
    (s : (authGMWHybridWord n cap p.secParam p.corrupted).State)
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (authGMWHybridWord n cap) (subIface n)
        (WordInterface.protocol (authGMWPartyPort n) (authGMWNetPort n))
        (fun _ _ => WordCodec.ofDecoder (hybridStateDecoder n))
        p req ((WordCodec.ofDecoder (hybridStateDecoder n)).enc s))) :
    res.2.length ≤
      ((WordCodec.ofDecoder (hybridStateDecoder n)).enc s).length +
        (hybridGrowthSlope n *
          (((authGMWPartyPort n).query
              ((authGMWPartyPort n).queryDecoder.decode req.2)).length +
            ((authGMWNetPort n).query
              ((authGMWNetPort n).queryDecoder.decode req.2)).length) +
          hybridGrowthConst n) := by
  let s0 : HybridState n := s
  let sd := (hybridStateDecoder n).decode (encHybridState n s0)
  have hsd : sd = s0 := (hybridStateDecoder n).decode_enc s0
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordCodec.ofDecoder, authGMWHybridWord, StateT.run] at hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    split_ifs at hy
    · have hy2 : y.2 = sd := congrArg Prod.snd (WordInterface.eq_of_mem_lowerWith_pure hy)
      change (encHybridState n y.2).length ≤ (encHybridState n s0).length + _
      rw [hy2, hsd]; exact Nat.le_add_right _ _
    · let q := (authGMWPartyPort n).queryDecoder.decode w
      have hy2 : y.2 = sd.updParty q.1 ((sd.party q.1).stepInput (cap p.secParam) q.1 q.2).2 :=
        congrArg Prod.snd (WordInterface.eq_of_mem_lowerWith_pure hy)
      change (encHybridState n y.2).length ≤ (encHybridState n s0).length + _
      rw [hy2, hsd]
      refine (length_partyStep_hybrid_le (cap p.secParam) q s0).trans ?_
      have := Nat.mul_le_mul_left (hybridGrowthSlope n)
        (Nat.le_add_right ((authGMWPartyPort n).query q).length
          ((authGMWNetPort n).query ((authGMWNetPort n).queryDecoder.decode w)).length)
      dsimp only [q] at this ⊢; omega
  · dsimp only [wordHandle] at hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    let q := (authGMWNetPort n).queryDecoder.decode w
    have hb := length_netHandleWord_le p.secParam (cap p.secParam) p.replyBound p.corrupted
      q sd y hy
    rw [hsd] at hb
    refine hb.trans ?_
    have := Nat.mul_le_mul_left (hybridGrowthSlope n)
      (Nat.le_add_left ((authGMWNetPort n).query q).length
        ((authGMWPartyPort n).query ((authGMWPartyPort n).queryDecoder.decode w)).length)
    dsimp only [q, s0, WordCodec.ofDecoder] at this ⊢; omega

private noncomputable def authGMWHybridWordCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (authGMWHybridWord n cap) (subIface n)
      (WordInterface.protocol (authGMWPartyPort n) (authGMWNetPort n)) where
  codec _ _ := WordCodec.ofDecoder (hybridStateDecoder n)
  init :=
    (isPPTOn_iff_encoded.mp
      (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encHybridState n)
        ({} : HybridState n)).isPPTOn).congr fun _ => rfl
  handle := authGMWHybridWordCert_handle n hcap
  normalize := WordCodec.computable_normalize_ofDecoder (hybridStateDecoder n)
  growth _ w :=
    hybridGrowthSlope n *
      (((authGMWPartyPort n).query ((authGMWPartyPort n).queryDecoder.decode w)).length +
        ((authGMWNetPort n).query ((authGMWNetPort n).queryDecoder.decode w)).length) +
      hybridGrowthConst n
  growth_poly := ((PolyBounded.const (hybridGrowthSlope n)).mul
    (((authGMWPartyPort n).queryDecoder.computableInPolyTime.polyBounded_length.add
      (authGMWNetPort n).queryDecoder.computableInPolyTime.polyBounded_length).comp
      (g := Prod.snd)
      (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)).add
    (.const (hybridGrowthConst n))
  preserve := authGMWHybridWordCert_preserve n cap

/-! ### Composed request-cost budget, routed subroutine certificate, and public theorems -/

private noncomputable def compNetBudget (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n) (w : List Bool) : ℕ :=
  netCostBound n p.secParam (cap p.secParam) +
    ((authGMWCompNetPort n).query ((authGMWCompNetPort n).queryDecoder.decode w)).length + 1

private theorem computable_compNetBudget (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun x : PPTParam n × List Bool => compNetBudget n cap x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
  have hκ : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
  have hmLen := ComputableInPolyTime.length_bits.comp
    ((computable_authGMWMultiCap n hcap).encoding_comp.comp hκ)
  have hpLen := ComputableInPolyTime.length_bits.comp
    ((computable_authGMWPairCap hcap).encoding_comp.comp hκ)
  have hqLen := ComputableInPolyTime.length_bits.comp
    ((authGMWCompNetPort n).queryDecoder.computableInPolyTime.encoding_comp.comp
      (.snd (encPPTParam n) encBits))
  dsimp only [Function.comp_def, authGMWMultiCap, authGMWPairCap] at hmLen hpLen hqLen
  realize_ppt [compNetBudget, netCostBound, singleQueryCostBound, slotLenBound]

private theorem isCostBounded_wrap_handle (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n)
    (req : (WordInterface.protocol (authGMWPartyPort n) (authGMWCompNetPort n)).Channel × List Bool)
    (s : HybridState n) :
    let iS := SSP.depSessionInterface fun j : Fin (pairCount n + 1) =>
      WordInterface.exec (authGMWSubPartyPort n j) (authGMWSubNetPort n j)
    OracleComp.IsCostBounded iS.requestCost
      (((pkgMultiHybridWrap
          (hetReplyPkg (pairCount n + 1) (AuthGMWSubOut n) (AuthGMWSubBackR n)).inj
          (authGMWHybridWord n cap p.secParam p.corrupted)).handle
        ((WordInterface.protocol (authGMWPartyPort n) (authGMWCompNetPort n)).decodeQuery
          req.1 req.2)).run s)
      (compNetBudget n cap p req.2) := by
  intro iS
  let inj := (hetReplyPkg (pairCount n + 1) (AuthGMWSubOut n) (AuthGMWSubBackR n)).inj
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · refine (isCostBounded_liftHetMultiParty (authGMWSubPartyPort n) (authGMWSubNetPort n)
      ?_).mono (Nat.zero_le _)
    dsimp only [authGMWHybridWord, StateT.run]
    split_ifs <;> exact .pure _ 0
  · change OracleComp.IsCostBounded _ (((pkgMultiHybridWrap inj
      (authGMWHybridWord n cap p.secParam p.corrupted)).handle
      (.inr ((authGMWCompNetPort n).queryDecoder.decode w))).run s) _
    dsimp only [compNetBudget]
    cases (authGMWCompNetPort n).queryDecoder.decode w with
    | outer nq =>
      let s0 : (authGMWHybridWord n cap p.secParam p.corrupted).State := s
      change OracleComp.IsCostBounded _ (liftHetMultiParty ((Sum.inl <$>
        (authGMWHybridWord n cap p.secParam p.corrupted).handle (.inr nq)).run s0)) _
      rw [StateT.run_map, liftHetMultiParty_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((isCostBounded_liftHetMultiParty (authGMWSubPartyPort n) (authGMWSubNetPort n)
          (isCostBounded_netHandleWord p.secParam (cap p.secParam) p.corrupted nq s)).mono
          (by omega))
    | sub j sq =>
      change OracleComp.IsCostBounded _ ((StateT.lift ((fun r => Sum.inr (inj j r)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n (AuthGMWSubIn n) (AuthGMWSubOut n)
          (fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
          (fun j => RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j))) ⟨j, .inr sq⟩)).run s) _
      simp only [StateT.run_lift, bind_pure_comp, Functor.map_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query (cost := iS.requestCost) (Sum.inr ⟨j, .inr sq⟩)).mono ?_)
      have hle : ((authGMWSubNetPort n j).query sq).length ≤
          ((authGMWCompNetPort n).query (.sub j sq)).length := by
        change _ ≤ (true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
          (j, (authGMWSubNetPort n j).query sq)).length
        enc_len
      change ((authGMWSubNetPort n j).query sq).length + 1 ≤ _
      omega

private theorem hetSessionRouterWord_exists_poly_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    let iS := SSP.depSessionInterface fun j : Fin (pairCount n + 1) =>
      WordInterface.exec (authGMWSubPartyPort n j) (authGMWSubNetPort n j)
    ∃ (d : PPTCertificate
        (fun κ C => hetSessionRouter C fun j => authGMWSubFamilyWord n cap j κ C)
        WordInterface.empty iS) (cK dK : ℕ),
      StepPolyBounded d cK dK := by
  obtain ⟨c0, d0, cert0, h0⟩ := StepPolyBounded.exists_routeCorrupt_ideal (cR := 6)
    (fMultiHComWord_isPPT n (computable_authGMWMultiCap n hcap))
    (fun i x s y hy => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      have hfst : (s.stepInput i x).1 = ((s.toMultiHComState n).stepInput i x).1 :=
        congrArg Prod.fst (s.stepInput_toMultiHComState i x)
      have hr := length_reply_multiHComPartyPort_le i x (s.toMultiHComState n)
      change ((multiHComPartyPort n).reply (s.stepInput i x).1).length ≤
        6 * (((multiHComPartyPort n).query (i, x)).length + 1)
      rw [hfst]; omega)
    (fun bq s y hy => by
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      have hfst : (s.stepBackdoor bq).1 = ((s.toMultiHComState n).stepBackdoor bq).1 :=
        congrArg Prod.fst (s.stepBackdoor_toMultiHComState bq)
      have hr := length_reply_multiHComBackPort_le bq (s.toMultiHComState n)
      rw [hfst]; omega)
  obtain ⟨c2, hc2⟩ := fHComMulWord_exists_linear_cert (computable_authGMWPairCap hcap)
  have hlin : ∀ a b : ℕ, a + 64 * b + 256 ≤ a + 256 * (b + 1) ^ 1 := fun a b => by
    rw [pow_one]
    omega
  have hc2' : StepPolyBounded c2 256 1 := fun p q s y hy =>
    let ⟨h1, h2⟩ := hc2 p q s y hy
    ⟨h1.trans (hlin _ _), h2.trans (hlin _ _)⟩
  choose certP hP using fun e : Fin (pairCount n) =>
    hc2'.embedPairRouted hcomMulIn hcomMulBackPort (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  let M (j : Fin (pairCount n + 1)) κ C := corruptRouter C (authGMWSubFamilyWord n cap j κ C)
  let iE j := WordInterface.exec (authGMWSubPartyPort n j) (authGMWSubNetPort n j)
  let certs : (j : Fin (pairCount n + 1)) → PPTCertificate (M j) WordInterface.empty (iE j) :=
    Fin.cases cert0 certP
  refine ⟨parFinDepCert certs, 2 * (c0 + (256 * 3 ^ 1 + 1)), d0 + 1,
    StepPolyBounded.parFinDep (by
      refine Fin.cases (h0.mono (by omega) (by omega)) fun e => (hP e).mono (by omega) (by omega))⟩

/-- Every subroutine session `j : Fin (pairCount n + 1)` of `authGMWSubFamilyWord n cap` is uniform
strict PPT (`Protocol.IsPPT`) over `(authGMWSubPartyPort n j, authGMWSubBackPort n j)` for every
fixed `n ≥ 1` whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWSubFamilyWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (j : Fin (pairCount n + 1)) :
    (authGMWSubFamilyWord n cap j).IsPPT (authGMWSubPartyPort n j) (authGMWSubBackPort n j) := by
  refine Fin.cases ?_ (fun e => ?_) j
  · exact (fMultiHComWord_isPPT n (computable_authGMWMultiCap n hcap)).toProtocol
  · exact embedPair_isPPT hcomMulIn hcomMulBackPort (pair0 e) (pair1 e) (pair0_ne_pair1 e)
      (fHComMulWord_isPPT (computable_authGMWPairCap hcap)).toProtocol

/-- `authGMWHybridWord n cap` is uniform strict PPT (`HetMultiHybridProtocol.IsPPT`) over
`(authGMWPartyPort n, authGMWNetPort n, authGMWSubPartyPort n)` for every fixed `n ≥ 1` whenever
`cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWHybridWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWHybridWord n cap).IsPPT
      (authGMWPartyPort n) (authGMWNetPort n) (authGMWSubPartyPort n) :=
  ⟨authGMWHybridWordCert n hcap⟩

/-- In the composed word-port UC model over `(authGMWPartyPort n, authGMWCompNetPort n)`,
`authGMWWordProtocol n cap` is uniform strict PPT (`Protocol.IsPPT`) for every fixed `n ≥ 1`
(including `n = 1` and `n = 2`) whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem authGMWWordProtocol_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordProtocol n cap).IsPPT (authGMWPartyPort n) (authGMWCompNetPort n) := by
  obtain ⟨d, cK, dK, hd⟩ := hetSessionRouterWord_exists_poly_cert n hcap
  let a := (authGMWHybridWordCert n hcap).hetMultiHybridWrap (authGMWSubNetPort n)
  have hB := computable_compNetBudget n hcap
  have hBp := (ComputableInPolyTime.unary_pow dK).comp hB
  have hK : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => cK * compNetBudget n cap x.1 x.2 ^ dK)
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
  refine a.isPPT_comp_of_steady_budget d
    (fun _ _ _ => by simp only [a, PPTCertificate.hetMultiHybridWrap_growth,
      authGMWHybridWordCert]; exact le_rfl)
    (compNetBudget n cap) (fun p w => cK * compNetBudget n cap p w ^ dK)
    hB hK (isCostBounded_wrap_handle n cap) fun p w q s y hfit hy => ?_
  obtain ⟨hr, hs⟩ := hd p q s y hy
  have hrate : cK * (((SSP.depSessionInterface fun j =>
      WordInterface.exec (authGMWSubPartyPort n j) (authGMWSubNetPort n j)).request q).length + 1) ^
        dK ≤
      cK * compNetBudget n cap p w ^ dK * (((SSP.depSessionInterface fun j =>
        WordInterface.exec (authGMWSubPartyPort n j) (authGMWSubNetPort n j)).request q).length +
          1) :=
    (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left hfit dK)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact ⟨hr.trans (Nat.add_le_add_left hrate _), hs.trans (Nat.add_le_add_left hrate _)⟩

/-! ### Checked non-vacuity and boundary witness -/

private example :
    (authGMWWordProtocol 1 fun _ => 0).IsPPT (authGMWPartyPort 1) (authGMWCompNetPort 1) ∧
      (authGMWWordProtocol 2 fun _ => 4).IsPPT (authGMWPartyPort 2) (authGMWCompNetPort 2) ∧
      (authGMWWordProtocol 3 id).IsPPT (authGMWPartyPort 3) (authGMWCompNetPort 3) ∧
      Protocol.IsPPT (fun κ C => corruptRouter C (authGMWWordProtocol 3 id κ C))
        (authGMWPartyPort 3) (authGMWRealNetPort 3) :=
  let hid := ComputableInPolyTime.unary_to_binary
  ⟨authGMWWordProtocol_isPPT 1 (.const 0), authGMWWordProtocol_isPPT 2 (.const 4),
    authGMWWordProtocol_isPPT 3 hid,
    (authGMWWordProtocol_isPPT 3 hid).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort 3))⟩

end Cslib.Crypto.Protocols.UC

end
