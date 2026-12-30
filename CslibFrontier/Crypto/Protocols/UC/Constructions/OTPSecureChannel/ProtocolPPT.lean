/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT certificates for `padProtocol` and `WordPort.hetMultiNet` simulator composition

Translates `padSimCleanCertificate` and `padSimCleanWith_isReplyBounded` from `padRealPort` to
`padHetRealPort` (`WordPort.hetMultiNet`) for composing `padSimCleanWith` with strict-PPT outer
adversaries, and proves uniform strict-PPT and all-state reply bounds for `padProtocol`. Fixed
two-party (`Fin 2`) static-corruption pull model; no ITM UC equivalence [Canetti2020] is claimed.

## Main definitions and results

* `padSubPartyPort`, `padHetRealPort`: subroutine party ports and `WordPort.hetMultiNet` real port.
* `encPadProtoState`, `padProtoStateDecoder`: binary codec for `PadState` (matching `encKeState`).
* `isPPT_compSim_padSimCleanWith_het`, `isOraclePPTOn_padProtocol_party`, `isPPT_padProtocol`,
  `padProtocol_isReplyBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §4 (context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Subroutine party `WordPort` family for `padProtocol` (`keParty` at `0`, `authPartyPort` `1`). -/
abbrev padSubPartyPort : (j : Fin 2) → WordPort (Fin 2 × padSubIn j) (Option (padSubOut j))
  | 0 => keParty | 1 => authPartyPort

/-- Corruption-routed `WordPort` for `padProtocol` indexed via `WordPort.hetMultiNet`. -/
noncomputable abbrev padHetRealPort : WordPort PadRealQ PadRealR :=
  WordPort.sum smtParty (WordPort.hetMultiNet (WordPort.ofDecoder .unit .unit) fun j =>
    WordPort.sum (padSubPartyPort j) (match j with | 0 => keBack | 1 => authBack))

private abbrev uPort : WordPort Unit Unit := WordPort.ofDecoder .unit .unit
private noncomputable abbrev padI := hetMultiPartyInterface padSubPartyPort

private noncomputable def toPadRealQ (w : List Bool) : List Bool :=
  if w.headD false then
    if w.tail.headD false then true :: true ::
      decide ((Decoder.finite (Fin 2)).decode (undelimit w.tail.tail) = 1) ::
        dropDelimited w.tail.tail
    else [true, false]
  else false :: w.tail

private noncomputable def toPadHetR (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then true :: true :: encProd (encFinite (Fin 2)) encBits
    (if w.tail.tail.headD false then 1 else 0, w.tail.tail.tail) else w

private theorem decode_toPadRealQ (w : List Bool) :
    padRealPort.queryDecoder.decode (toPadRealQ w) = padHetRealPort.queryDecoder.decode w := by
  dsimp only [toPadRealQ, padRealPort, padHetRealPort, padHetNetPort, WordPort.sum,
    WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.sum, Decoder.mapEquiv,
    Decoder.map, Decoder.unit]
  cases w.headD false
  · simp
  · cases w.tail.headD false
    · simp [PadHetNetQ.equivSum]
    · simp only [↓reduceIte, List.headD_cons, List.tail_cons, Nat.zero_lt_succ, dite_true]
      generalize (Decoder.finite (Fin 2)).decode (undelimit w.tail.tail) = j
      fin_cases j <;> rfl

private theorem toPadHetR_reply : ∀ r : PadRealR,
    toPadHetR (padRealPort.reply r) = padHetRealPort.reply r
  | .inl _ | .inr (.inl ()) | .inr (.inr ⟨0, _⟩) | .inr (.inr ⟨1, _⟩) => rfl

private noncomputable def padSimCleanHetCert (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : PPTCertificate (padSimCleanWith P gen) (WordInterface.net smtNet)
      (WordInterface.net padHetRealPort) :=
  let c := padSimCleanCertificate P h
  let eH := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hQ : ComputableInPolyTime toPadRealQ encBits encBits := by
    have _ := (Decoder.finite (Fin 2)).computableInPolyTime
    realize_ppt [toPadRealQ]
  have hR : ComputableInPolyTime toPadHetR encBits encBits := by realize_ppt [toPadHetR]
  have hprep : ComputableInPolyTime (fun ⟨p, ⟨_, w⟩, sw⟩ =>
      (p, ((), toPadRealQ w), sw)) eH eH :=
    (ComputableInPolyTime.fst _ _).prod
      (((ComputableInPolyTime.const ()).prod
        (hQ.comp ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))).prod
        ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
  { codec := c.codec, init := c.init, normalize := c.normalize
    handle := ((c.handle.preprocess hprep).map ((hR.comp (.fst _ _)).prod (.snd _ _))).of_eq
      fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ => (Functor.map_map _ _ _).trans (congrArg₂ (· <$> ·)
        (funext fun y : PadRealR × PadSimState => Prod.ext (toPadHetR_reply y.1) rfl)
        (congrArg (fun q : PadRealQ => (ProbOracleComp.lowerWith (WordInterface.net smtNet)
          p.replyBound (((padSimCleanWith P gen p.secParam p.corrupted).handle q).run
            ((c.codec p.secParam p.corrupted).decode sw)) :
          FunctionOracleComp Unit (PadRealR × PadSimState))) (decode_toPadRealQ w)))
    growth := fun p w => c.growth p (toPadRealQ w)
    growth_poly := c.growth_poly.comp (g := fun x : PPTParam 2 × List Bool => (x.1, toPadRealQ x.2))
      ((ComputableInPolyTime.fst _ _).prod (hQ.comp (.snd _ _))).polyBounded_length
    preserve := fun p ⟨⟨⟩, w⟩ s _ hres => by
      let cd := c.codec p.secParam p.corrupted
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      exact c.preserve p ((), toPadRealQ w) s (padRealPort.reply y.1, _)
        (OracleComp.mem_supportWith_map_iff.mpr ⟨y, Eq.mpr (congrArg (fun q =>
          y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net smtNet) p.replyBound
            (((padSimCleanWith P gen p.secParam p.corrupted).handle q).run (cd.decode (cd.enc s)))))
          (decode_toPadRealQ w)) hy, rfl⟩) }

private theorem padSimCleanWith_isReplyBounded_het (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : Machine.IsReplyBounded (padSimCleanWith P gen)
      (WordInterface.net smtNet) (WordInterface.net padHetRealPort) := by
  obtain ⟨B, hB, hle⟩ := padSimCleanWith_isReplyBounded P h
  let K := 2 * (encFinite (Fin 2) 0).length + 2 * (encFinite (Fin 2) 1).length + 2
  refine ⟨fun p => B p + K, hB.add (.const K), fun p q s y hy =>
    le_trans ?_ (Nat.add_le_add_right (hle p q s y hy) K)⟩
  rcases y.1 with _ | ⟨⟩ | ⟨j, b⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · fin_cases j
    · change (encProd (encFinite (Fin 2)) encBits (0, keNet.reply b)).length + 2 ≤
        (keNet.reply b).length + 3 + K
      enc_len [K]
    · change (encProd (encFinite (Fin 2)) encBits (1, authIdealNetPort.reply b)).length + 2 ≤
        (authIdealNetPort.reply b).length + 3 + K
      enc_len [K]

/-- Composing `padSimCleanWith P gen` with a strict-PPT adversary on `padHetRealPort` is PPT. -/
theorem isPPT_compSim_padSimCleanWith_het (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) {AQ AR : Type} {ext : WordPort AQ AR}
    {M : Adversary 2 AQ AR PadRealQ PadRealR} (hM : M.IsPPT padHetRealPort ext) :
    (compSim (padSimCleanWith P gen) M).IsPPT smtNet ext := by
  obtain ⟨certM⟩ := hM
  obtain ⟨B, hB, hstate⟩ := padSimCleanWith_boundedState P h
  exact certM.isPPT_comp_of_replyBounded_boundedState (padSimCleanHetCert P h)
    (padSimCleanWith_isReplyBounded_het P h) B hB hstate

/-- Canonical bit-string encoding for `PadState` (`pending` message and `sent` flag). -/
dec_structure encPadProtoState padProtoStateDecoder : PadState where
  pending : (Decoder.option Decoder.bits), sent : Decoder.bool

private noncomputable abbrev ePS := encProd (encPPTParam 2) encPadProtoState

private theorem isOraclePPTOn_hetPartyCall {α : Type} {input : α ↪ List Bool} (j : Fin 2)
    {q : α → Fin 2 × padSubIn j} {lim : α → ℕ}
    (hq : ComputableInPolyTime q input (padSubPartyPort j).query)
    (hlim : ComputableInPolyTime lim input encUnary) :
    IsOraclePPTOn (Operation := Fin 2) input (padSubPartyPort j).reply fun a =>
      ProbOracleComp.lowerWith padI (lim a) (ProbOracleComp.query
        (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨j, (q a).1, (q a).2⟩) :=
  ((IsOraclePPTOn.query_take j hq.encoding_comp hlim).map
    (padSubPartyPort j).replyDecoder.computableInPolyTime).of_eq fun _ =>
      (ProbOracleComp.simulate_query _ _).symm

section PadProtocol

variable (P : PadScheme)
  (hmsg : ComputableInPolyTime (fun x : ℕ × List Bool => P.msgDom x.1 x.2)
    (encProd encUnary encBits) encBool)
  (hmask : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
      let km := x.2
      P.mask x.1 km.1 km.2)
    (encProd encUnary (encProd encBits encBits)) encBits)
  (hunmask : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
      let km := x.2
      P.unmask x.1 km.1 km.2)
    (encProd encUnary (encProd encBits encBits)) encBits)

private theorem support_padProtocol_party (p : PPTParam 2) (i : Fin 2) (inp : SmtInput)
    (s : PadState) {y : Option (List Bool) × PadState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith padI p.replyBound
      (((padProtocol P p.secParam p.corrupted).handle (.inl (i, inp))).run s))) :
    (encPadProtoState y.2).length ≤
        (encPadProtoState s).length + 2 * ((smtParty.query (i, inp)).length + 1) ∧
      (y.1 = none ∨ ∃ u₁ u₂ k ct, u₁.length ≤ p.replyBound ∧ u₂.length ≤ p.replyBound ∧
        keParty.replyDecoder.decode u₁ = some k ∧ authPartyPort.replyDecoder.decode u₂ = some ct ∧
        y.1 = some (P.unmask p.secParam k ct)) := by
  have hcl : (s.clean P p.secParam).pending = s.pending ∨
      (s.clean P p.secParam).pending = none := by
    cases hs : s.pending <;> simp only [PadState.clean, hs, Option.filter]
    · exact .inr trivial
    · split_ifs <;> simp
  have hpen (t : PadState) (h : t.pending = s.pending ∨ t.pending = none ∨
      ∃ m, inp = .send m ∧ t.pending = some m) :
      (encPadProtoState t).length ≤
        (encPadProtoState s).length + 2 * ((smtParty.query (i, inp)).length + 1) := by
    rcases h with hp | hn | ⟨m, rfl, ht⟩
    · enc_len [encPadProtoState_apply, encPadProtoStateFields, hp]
    · enc_len [encPadProtoState_apply, encPadProtoStateFields, hn]
    · have hm : m.length + 1 ≤ (smtParty.query (i, .send m)).length := by
        change m.length + 1 ≤ (encProd (encFinEnum (Fin 2)) smtIn.query (i, .send m)).length
        enc_len [show (smtIn.query (.send m)).length = m.length + 1 from rfl]
      enc_len [encPadProtoState_apply, encPadProtoStateFields, ht]
  rcases WordInterface.mem_lowerWith_ite hy with ⟨_, h⟩ | ⟨_, h⟩
  · exact WordInterface.eq_of_mem_lowerWith_pure h ▸ ⟨hpen s (.inl rfl), .inl rfl⟩
  · rcases WordInterface.mem_lowerWith_ite h with ⟨_, h0⟩ | ⟨_, h1⟩
    · set s₁ := (s.clean P p.secParam).record P p.secParam inp
      have hs₁ : s₁.pending = s.pending ∨ s₁.pending = none ∨
          ∃ m, inp = .send m ∧ s₁.pending = some m := by
        cases inp with
        | recv => exact hcl.imp_right .inl
        | send m =>
          dsimp only [s₁, PadState.record]
          split_ifs
          · exact .inr (.inr ⟨m, rfl, rfl⟩)
          · exact hcl.imp_right .inl
      rcases WordInterface.mem_lowerWith_ite h0 with ⟨_, hb⟩ | ⟨_, hp⟩
      · obtain ⟨_ | _, -, hr⟩ := WordInterface.mem_lowerWith_bind_iff.mp hb
        · exact WordInterface.eq_of_mem_lowerWith_pure hr ▸ ⟨hpen s₁ hs₁, .inl rfl⟩
        · cases hsp : s₁.pending <;> simp only [hsp] at hr
          · exact WordInterface.eq_of_mem_lowerWith_pure hr ▸ ⟨hpen _ (.inr (.inl hsp)), .inl rfl⟩
          · obtain ⟨_, -, hq⟩ := WordInterface.mem_lowerWith_bind_iff.mp hr
            exact WordInterface.eq_of_mem_lowerWith_pure hq ▸ ⟨hpen _ (hsp ▸ hs₁), .inl rfl⟩
      · exact WordInterface.eq_of_mem_lowerWith_pure hp ▸ ⟨hpen s₁ hs₁, .inl rfl⟩
    · obtain ⟨r, hr, h1'⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
      obtain ⟨c, hc, hp⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1'
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hp
      refine ⟨hpen _ (hcl.imp_right .inl), ?_⟩
      rcases r, c with ⟨_ | k, _ | ct⟩ <;> first
        | exact .inl rfl
        | (obtain ⟨u₁, hu₁, hk⟩ := padI.exists_word_of_mem_support_lowerWith_query _ _ hr
           obtain ⟨u₂, hu₂, hct⟩ := padI.exists_word_of_mem_support_lowerWith_query _ _ hc
           exact .inr ⟨u₁, u₂, k, ct, hu₁, hu₂, hk, hct, rfl⟩)

include hmsg in
private theorem computable_padState_clean :
    ComputableInPolyTime (fun x : ℕ × PadState => x.2.clean P x.1)
      (encProd encUnary encPadProtoState) encPadProtoState := by
  have _ := hmsg
  realize_ppt [PadState.clean]

include hmsg hmask hunmask in
/-- Uniform strict-PPT handler certificate for the party interface of `padProtocol P`. -/
theorem isOraclePPTOn_padProtocol_party :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) encPadProtoState) smtParty.query)
      (encProd smtParty.reply encPadProtoState)
      fun ⟨⟨p, s⟩, q⟩ => ProbOracleComp.lowerWith (hetMultiPartyInterface padSubPartyPort)
        p.replyBound (((padProtocol P p.secParam p.corrupted).handle (.inl q)).run s) := by
  let X := (PPTParam 2 × PadState) × (Fin 2 × SmtInput)
  let paramOf : X → PPTParam 2 := fun ((p, _), _) => p
  let recOf : X → PadState := fun ((p, s), (_, i)) => (s.clean P p.secParam).record P p.secParam i
  have _ := computable_padState_clean P hmsg
  have _ : ComputableInPolyTime SmtInput.equivOption smtIn.query (encSilentOption encBits) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime AuthInput.send encBits authIn.query :=
    (ComputableInPolyTime.optionSome encBits).of_enc_eq fun _ => rfl
  have hp := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst ePS smtParty.query)
  have hsec := (by realize_ppt : ComputableInPolyTime PPTParam.secParam _ encUnary).comp hp
  have hlim := (by realize_ppt : ComputableInPolyTime PPTParam.replyBound _ encUnary).comp hp
  have hcl := (computable_padState_clean P hmsg).comp
    (hsec.prod ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
  have hrec : ComputableInPolyTime recOf (encProd ePS smtParty.query) encPadProtoState :=
    ((by realize_ppt : ComputableInPolyTime (fun ((k, sc), i) => (SmtInput.equivOption i).elim sc
      fun m => if sc.pending.isNone && P.msgDom k m then { sc with pending := some m } else sc)
      _ encPadProtoState).comp ((hsec.prod hcl).prod ((ComputableInPolyTime.snd _ _).comp
      (.snd _ _)))).of_enc_eq fun ⟨_, ⟨_, i⟩⟩ => by cases i <;> rfl
  have hsecO := hsec.comp (ComputableInPolyTime.fst (encProd ePS smtParty.query) keParty.reply)
  have hlimO := hlim.comp (ComputableInPolyTime.fst (encProd ePS smtParty.query) keParty.reply)
  have hrecv : ComputableInPolyTime (fun ((k, r), c) =>
      r.elim none fun kv => c.elim none fun ct => some (P.unmask k kv ct))
      (encProd (encProd encUnary keParty.reply) authPartyPort.reply) smtParty.reply := by
    have hu := hunmask
    dsimp only at hu
    realize_ppt
  have hcond := (by realize_ppt : ComputableInPolyTime (fun s : PadState =>
    s.pending.isSome && !s.sent) encPadProtoState encBool).comp hrec
  refine padI.isOraclePPTOn_lowerWith_ite (computable_finset_mem (by realize_ppt)
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
    (padI.isOraclePPTOn_lowerWith_pure (by realize_ppt))
    (padI.isOraclePPTOn_lowerWith_ite (by realize_ppt) (padI.isOraclePPTOn_lowerWith_cond hcond
      (padI.isOraclePPTOn_lowerWith_bind (isOraclePPTOn_hetPartyCall 0 (q := fun _ => (0, ()))
        (.const _) hlim) ((padI.isOraclePPTOn_lowerWith_optionCases2 encBits encBits
          (lim := fun z : X × Option (List Bool) => (paramOf z.1).replyBound)
          (o₁ := Prod.snd) (o₂ := fun z => (recOf z.1).pending)
          (hs := fun z k m => ProbOracleComp.query
            (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨1, 0,
              .send (P.mask (paramOf z.1).secParam k m)⟩ >>= fun _ =>
                pure (none, { recOf z.1 with sent := true }))
          (hn := fun z => pure (none, recOf z.1)) (.snd _ _)
          ((by realize_ppt : ComputableInPolyTime PadState.pending _ _).comp (hrec.comp (.fst _ _)))
          (padI.isOraclePPTOn_lowerWith_bind (isOraclePPTOn_hetPartyCall 1
            (q := fun z : (X × Option (List Bool)) × (List Bool × List Bool) =>
              let x := z.1
              let km := z.2
              (0, .send (P.mask (paramOf x.1).secParam km.1 km.2)))
            (((ComputableInPolyTime.const (0 : Fin 2)).prod (by realize_ppt)).comp
              (hmask.comp ((hsecO.comp (.fst _ _)).prod (.snd _ _)))) (hlimO.comp (.fst _ _)))
            (padI.isOraclePPTOn_lowerWith_pure (by realize_ppt)))
          (padI.isOraclePPTOn_lowerWith_pure (by realize_ppt))).of_eq fun ⟨x, r⟩ => by
            cases r <;> cases hsp : (recOf x).pending <;> simp only [Option.elim, hsp] <;>
              dsimp only [paramOf, recOf]))
      (padI.isOraclePPTOn_lowerWith_pure ((ComputableInPolyTime.const none).prod hrec)))
      (padI.isOraclePPTOn_lowerWith_bind (isOraclePPTOn_hetPartyCall 0 (q := fun _ => (1, ()))
        (.const _) hlim) (padI.isOraclePPTOn_lowerWith_bind (isOraclePPTOn_hetPartyCall 1
        (q := fun _ => (1, .recv)) (.const _) hlimO) (padI.isOraclePPTOn_lowerWith_pure
          ((hrecv.comp (((hsecO.prod (.snd _ _)).comp (.fst _ _)).prod (.snd _ _))).of_enc_eq
            (fun ⟨⟨_, r⟩, c⟩ => by cases r <;> cases c <;> rfl) |>.prod (by realize_ppt))))))

include hmsg hmask hunmask in
/-- `padProtocol P` is uniform strict PPT when `P.msgDom`, `P.mask`, and `P.unmask` are polytime. -/
theorem isPPT_padProtocol :
    (padProtocol P).IsPPT smtParty (WordPort.ofDecoder .unit .unit) padSubPartyPort := by
  let d := padProtoStateDecoder
  have _ := computable_padState_clean P hmsg
  let g w := 2 * ((smtParty.query (smtParty.queryDecoder.decode w)).length + 1)
  exact ⟨{
    codec := fun _ _ => .ofDecoder d, normalize := WordCodec.computable_normalize_ofDecoder d
    init := (isPPTOn_iff_encoded.mp (ComputableInPolyTime.const (encIn := encPPTParam 2)
      (encOut := encPadProtoState) ({} : PadState)).isPPTOn).congr fun _ => rfl
    handle := IsOraclePPTOn.finite_cases
      (tagEncoding := encFinite (WordInterface.protocol smtParty uPort).Channel)
      (tag := fun ⟨_, ⟨c, _⟩, _⟩ => c) (branch := fun c ⟨p, ⟨_, w⟩, sw⟩ =>
        wordHandle (padProtocol P) padI (WordInterface.protocol smtParty uPort)
          (fun _ _ => .ofDecoder d) p (c, w) sw) (by realize_ppt) fun
      | .inl () => (PPTCertificate.ofDecoder_branch d smtParty
          (isOraclePPTOn_padProtocol_party P hmsg hmask hunmask)).congr fun _ _ _ _ => rfl
      | .inr () => (PPTCertificate.ofDecoder_branch d uPort
          (padI.isOraclePPTOn_lowerWith_pure (lim := fun | ((p, _), _) => p.replyBound)
            (by realize_ppt : ComputableInPolyTime (fun x : (PPTParam 2 × PadState) × Unit =>
              match x with | ((p, s), _) => ((), s.clean P p.secParam)) _ _))).congr
          fun _ _ _ _ => rfl
    growth := fun _ w => g w
    growth_poly := ((PolyBounded.const 2).mul
      (smtParty.queryDecoder.computableInPolyTime.polyBounded_length.add (.const 1))).comp
      (g := Prod.snd) (ComputableInPolyTime.snd _ _).polyBounded_length
    preserve := fun p ⟨c, w⟩ s _ hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      cases c with
      | inl u =>
        cases u
        have h := (support_padProtocol_party P p (smtParty.queryDecoder.decode w).1
          (smtParty.queryDecoder.decode w).2 (d.decode (encPadProtoState s)) hy).1
        rwa [show d.decode (encPadProtoState s) = s from d.decode_enc s] at h
      | inr u =>
        cases u
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
        change (encPadProtoState ((d.decode (encPadProtoState s)).clean P p.secParam)).length ≤ _
        rw [show d.decode (encPadProtoState s) = s from d.decode_enc s]
        obtain ⟨pend, sent⟩ := (s : PadState)
        cases pend with
        | none => exact Nat.le_add_right _ _
        | some m =>
          dsimp only [PadState.clean, Option.filter]
          split_ifs
          · exact Nat.le_add_right _ _
          · enc_len [encPadProtoState_apply, encPadProtoStateFields, g] }⟩

include hunmask in
/-- Every reply of `padProtocol P` from any state is polynomially bounded for polytime `unmask`. -/
theorem padProtocol_isReplyBounded :
    Machine.IsReplyBounded (padProtocol P) (hetMultiPartyInterface padSubPartyPort)
      (WordInterface.protocol smtParty (WordPort.ofDecoder .unit .unit)) := by
  obtain ⟨cu, ku, hcu⟩ := hunmask.polyBounded_length.exists_le
  obtain ⟨c1, d1, hc1⟩ := keParty.exists_decodeReply_length_bound
  obtain ⟨c2, d2, hc2⟩ := authPartyPort.exists_decodeReply_length_bound
  refine ⟨fun p => cu * (2 * p.secParam + 2 * (c1 * (p.replyBound + 1) ^ d1) +
      c2 * (p.replyBound + 1) ^ d2 + 3) ^ ku + 1, by growth_poly, ?_⟩
  rintro p (⟨i, inp⟩ | ⟨⟩) s y hy
  · rcases (support_padProtocol_party P p i inp s hy).2 with h | ⟨u₁, u₂, k, ct, h1, h2, hk, hct, h⟩
    · exact h ▸ Nat.zero_le _
    · have hkl : k.length + 1 ≤ _ := show (keParty.reply (some k)).length ≤ _ from hk ▸ hc1 _ u₁ h1
      have hctl : ct.length + 1 ≤ _ :=
        show (authPartyPort.reply (some ct)).length ≤ _ from hct ▸ hc2 _ u₂ h2
      rw [h]
      exact Nat.add_le_add_right ((hcu (p.secParam, k, ct)).trans
        (Nat.mul_le_mul_left cu (Nat.pow_le_pow_left (by enc_len) ku))) 1
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.zero_le _

end PadProtocol

end Cslib.Crypto.Protocols.UC
