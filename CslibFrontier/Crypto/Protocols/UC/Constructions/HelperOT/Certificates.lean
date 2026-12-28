/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Strict-PPT Certificates and Dyadic Boundary for Helper-Assisted OT

Intermediate fixed-group step toward `#1212` and `#10521` (both issues remain open, together with
growing-parameter uniformity `#5285`). All declarations in this module are original library results
(no cited theorem endpoint is claimed).

Over the total binary `WordPort` presentations of
`CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Ports.lean` and the shared
`fotBoolBackPort`, this module establishes:

* **Dyadic-free global reply bounds:** for every finite `M`, `helperOTProtocol M`,
  `(HelperOT.fot M).toProtocol`, and `helperOTSim M` have constant-bounded encoded replies, using
  Mathlib's `Set.Finite.bddAbove` on `Set.finite_range` together with the explicit linear bounds of
  `CslibFrontier/Crypto/Protocols/UC/Constructions/HelperOT/Ports.lean`.
* **Fixed-instance uniform strict-PPT certificates and closure:** `HelperOT.fot M` is uniform strict
  PPT for every `[Finite M]` (no `[AddCommGroup M]` or dyadic hypothesis). Under
  `∃ k, Fintype.card M = 2 ^ k`, both `helperOTProtocol M` and `helperOTSim M` admit
  constant-bounded-state `PPTCertificate`s (certifying `helperOTSim M` solely through its three
  public interface lemmas `helperOTSim_eq_zero`, `finite_helperOTSim_state`, and
  `helperOTSim_queriesSatisfy`, without importing private internals). Consequently,
  `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` closes `compSim (helperOTSim M) A`,
  `compSim (hybridSim (helperOTSim M)) A`, `compose ρ (helperOTProtocol M)`, and (dyadic-free)
  `compose ρ (HelperOT.fot M).toProtocol` with zero steadiness or request-cost restrictions on `A`
  or `ρ`.
* **Exact dyadic sharpness:** when `¬ ∃ k, Fintype.card M = 2 ^ k`, neither `helperOTProtocol M` nor
  `helperOTSim M` is strict PPT, because at `C = {0}` querying `deliverH2S` reveals a uniform mask
  hitting `0` with probability `(Fintype.card M)⁻¹`, which no closed fair-coin
  `Turing.MultiTapePTM` run can emit (`Turing.MultiTapePTM.eval_runClosed_apply_ne_inv`).

## Model boundary

* **Fixed message group (`#5285`):** `(M, encM, decM)` is fixed outside every `.IsPPT` statement;
  finite transition tables use `ComputableInPolyTime.of_finite`, `Decoder.finite`, and finite case
  dispatch. Uniformity is in `(κ, replyBound, C, req, state)`, not in `Fintype.card M`.
* **Exact dyadic sampling:** `helperOTProtocol M` and `helperOTSim M` draw exact
  `ProbComp.uniform M`, so exact strict PPT holds if and only if `∃ k, Fintype.card M = 2 ^ k`.
  Non-dyadic groups (such as `ZMod 3` or `ZMod 7`) require an approximate-sampling variant outside
  this module; `fot_isPPT_of_fixedFinite`, `compose_fot_isPPT_of_fixedFinite`, and all three
  `Machine.IsReplyBounded` theorems hold without the dyadic hypothesis.
* **Pull-based word-port UC (`#1212`, `#10521`):** fixed three-party (`Fin 3`), single-session,
  static-corruption, pull-based, uniform strict-PPT word-port UC. No equivalence with interactive
  Turing machine UC [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.HelperOT.helperOTProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.HelperOT.fot_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTSim_isReplyBounded`: dyadic-free constant global reply
  bounds.
* `Cslib.Crypto.Protocols.UC.HelperOT.fot_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTProtocol_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.helperOTSim_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.isPPT_compSim_helperOTSim_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.isPPT_compSim_hybridSim_helperOTSim_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.compose_helperOTProtocol_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.HelperOT.compose_fot_isPPT_of_fixedFinite`: fixed-instance uniform
  strict-PPT certificates and unrestricted `compSim` / `hybridSim` / `compose` closure.
* `Cslib.Crypto.Protocols.UC.HelperOT.not_helperOTProtocol_isPPT_of_not_dyadic`,
  `Cslib.Crypto.Protocols.UC.HelperOT.not_helperOTSim_isPPT_of_not_dyadic`: sharpness of the
  power-of-two cardinality hypothesis for exact fair-coin strict PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HelperOT

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Dyadic-free global reply bounds -/

section ReplyBounds

/-- Every activation of `helperOTProtocol M` emits a reply word of constant-bounded length on
`helperOTPartyPort decM` and `helperOTNetPort decM` (dyadic-free). -/
theorem helperOTProtocol_isReplyBounded {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    Machine.IsReplyBounded (helperOTProtocol M) WordInterface.empty
      (WordInterface.protocol (helperOTPartyPort decM) (helperOTNetPort decM)) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun m : M => (encM m).length).bddAbove
  have hm (m : M) : (encM m).length ≤ B := hB ⟨m, rfl⟩
  refine ⟨fun _ => max (3 * B + 5) (B + 7), .const _, fun _ q _ x _ => ?_⟩
  rcases q with _ | _
  · exact (length_helperOTPartyPort_reply_le decM hm x.1).trans
      (show B + 2 ≤ max (3 * B + 5) (B + 7) by omega)
  · exact length_helperOTNetPort_reply_le decM hm x.1

/-- Every activation of `(HelperOT.fot M).toProtocol` emits a reply word of constant-bounded length
on `helperOTPartyPort decM` and `fotBoolBackPort` (no `[AddCommGroup M]` or dyadic hypothesis). -/
theorem fot_isReplyBounded {M : Type} [Finite M] {encM : M ↪ List Bool} (decM : Decoder encM) :
    Machine.IsReplyBounded (fot M).toProtocol WordInterface.empty
      (WordInterface.protocol (helperOTPartyPort decM) fotBoolBackPort) := by
  let _ := finite_otBackdoorReply
  obtain ⟨B, hB⟩ := (Set.finite_range fun m : M => (encM m).length).bddAbove
  obtain ⟨bK, hbK⟩ :=
    (Set.finite_range fun r : OTBackdoorReply => (fotBoolBackPort.reply r).length).bddAbove
  refine ⟨fun _ => max (B + 2) bK, .const _, fun _ q _ x _ => ?_⟩
  rcases q with _ | _
  · exact (length_helperOTPartyPort_reply_le decM (fun m => hB ⟨m, rfl⟩) x.1).trans
      (le_max_left _ _)
  · exact (hbK ⟨x.1, rfl⟩).trans (le_max_right _ _)

/-- Every activation of `helperOTSim M` emits a reply word of constant-bounded length on
`helperOTRealNetPort decM` (dyadic-free). -/
theorem helperOTSim_isReplyBounded {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    Machine.IsReplyBounded (helperOTSim M)
      (WordInterface.net (helperOTIdealNetPort decM))
      (WordInterface.net (helperOTRealNetPort decM)) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun m : M => (encM m).length).bddAbove
  exact ⟨fun _ => max (3 * B + 5) (B + 7) + 1, .const _, fun _ _ _ x _ =>
    length_helperOTRealNetPort_reply_le decM (fun m => hB ⟨m, rfl⟩) x.1⟩

end ReplyBounds

/-! ### 2. Fixed-instance uniform strict-PPT certificates -/

section Certificates

private theorem finite_otInput (M : Type) [Finite M] : Finite (OTInput M) := by
  let _ : Finite (OTMessages M) :=
    Finite.of_injective (fun p : OTMessages M => (p.m₀, p.m₁)) fun ⟨_, _⟩ ⟨_, _⟩ h => by
      cases h
      rfl
  exact Finite.of_equiv _ (otInputEquiv M).symm

private theorem isOraclePPTOn_lowerWith_of_dyadic {ι β : Type} {I : ι → Type}
    [∀ q, Finite (I q)] (iI : WordInterface I) {out : β ↪ List Bool}
    (prog : ProbOracleComp I β) (hprog : AreDyadicDraws prog) :
    IsOraclePPTOn (Operation := iI.Channel) encUnary out
      (fun limit => ProbOracleComp.lowerWith iI limit prog) := by
  induction prog with
  | pure a => exact iI.isOraclePPTOn_lowerWith_pure (lim := id) (.const a)
  | liftBind cmd cont ih =>
    obtain ⟨hcmd, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    cases cmd with
    | inl m =>
      exact (iI.isOraclePPTOn_lowerWith_sampleBind (lim := id)
        (isPPTOn_fixedDyadicDraw encUnary m hcmd)
        (IsOraclePPTOn.finite_cases (tag := Prod.snd) (by polytime) fun v =>
          (ih v (hcont v)).preprocess (by polytime))).congr fun _ _ _ _ => rfl
    | inr req =>
      have hdec : ComputableInPolyTime (fun p : ℕ × List Bool => iI.decodeReply req p.2)
          (encProd encUnary encBits) (encFinite (I req)) :=
        (iI.computable_fixedDecodeReply req).comp (by polytime)
      refine (iI.isOraclePPTOn_lowerWith_queryBind (lim := id) (q := fun _ => req)
        (k := fun _ w => cont (iI.decodeReply req w)) (.const _) (.const _) (by polytime)
        (IsOraclePPTOn.finite_cases hdec fun r =>
          (ih r (hcont r)).preprocess (by polytime))).congr fun _ _ _ _ => ?_
      simp only [iI.decodeReply_reply]
      rfl

private theorem exists_fixedFinitePPTCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    [Finite ιE] [∀ q, Finite (I q)]
    (F : Finset (Fin 3) → Machine I E) [∀ C, Finite (F C).State]
    (iI : WordInterface I) (iE : WordInterface E)
    (hinit : ∀ C, OracleComp.QueriesSatisfy IsDyadicDraw (F C).init)
    (hstep : ∀ C q s, AreDyadicDraws (((F C).handle q).run s)) :
    ∃ (cert : PPTCertificate (fun (_ : ℕ) C => F C) iI iE) (B : ℕ),
      ∀ κ C s, ((cert.codec κ C).enc s).length ≤ B := by
  have hne (C : Finset (Fin 3)) : Nonempty (F C).State :=
    let ⟨s, _⟩ := (F C).init.eval.support_nonempty
    ⟨s⟩
  let dec (C : Finset (Fin 3)) : Decoder (encFinite (F C).State) :=
    let _ := hne C
    Decoder.finite (F C).State
  let cap : ℕ := Finset.univ.sup fun C : Finset (Fin 3) => Nat.card (F C).State
  have hfit (C : Finset (Fin 3)) (s : (F C).State) : (encFinite (F C).State s).length ≤ cap :=
    (length_encFinite_lt s).le.trans
      (Finset.le_sup (f := fun D : Finset (Fin 3) => Nat.card (F D).State) (Finset.mem_univ C))
  let Call := PPTParam 3 × (iE.Channel × List Bool) × List Bool
  let encCall := encHandlerCall (encPPTParam 3) (encFinite iE.Channel) encBits
  let decQ : iE.Channel × List Bool → ιE := fun rq => iE.decodeQuery rq.1 rq.2
  have hcor : ComputableInPolyTime (fun x : Call => x.1.corrupted) encCall
      (encFinite (Finset (Fin 3))) := by polytime [encCall, encHandlerCall]
  have hlim : ComputableInPolyTime (fun x : Call => x.1.replyBound) encCall encUnary := by
    polytime [encCall, encHandlerCall]
  have hreq : ComputableInPolyTime (fun x : Call => decQ x.2.1) encCall (encFinite ιE) :=
    iE.computable_fixedDecodeQuery.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hhandle : IsOraclePPTOn encCall (encProd encBits encBits)
      (fun x => wordHandle (fun (_ : ℕ) C => F C) iI iE
        (fun _ C => WordCodec.ofDecoder (dec C)) x.1 x.2.1 x.2.2) := by
    refine IsOraclePPTOn.finite_cases hcor
      (branch := fun C (x : Call) =>
        let q := decQ x.2.1
        (fun r => (iE.reply q r.1, encFinite (F C).State r.2)) <$>
          ProbOracleComp.lowerWith iI x.1.replyBound
            (((F C).handle q).run ((dec C).decode x.2.2))) fun C => ?_
    have hst : ComputableInPolyTime (fun x : Call => (dec C).decode x.2.2)
        encCall (encFinite (F C).State) :=
      (dec C).computableInPolyTime.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    refine IsOraclePPTOn.finite_cases (hreq.prod hst)
      (branch := fun (qs : ιE × (F C).State) (x : Call) =>
        (fun r => (iE.reply qs.1 r.1, encFinite (F C).State r.2)) <$>
          ProbOracleComp.lowerWith iI x.1.replyBound (((F C).handle qs.1).run qs.2))
      fun ⟨q, s⟩ => ?_
    let f := fun r : E q × (F C).State => (iE.reply q r.1, encFinite (F C).State r.2)
    have hmap : AreDyadicDraws (f <$> ((F C).handle q).run s) :=
      (OracleComp.queriesSatisfy_map_iff f _).mpr (hstep C q s)
    exact ((isOraclePPTOn_lowerWith_of_dyadic iI (out := encProd encBits encBits) _ hmap).preprocess
      hlim).congr fun _ _ _ _ => by
        dsimp only [Function.comp_apply]
        rw [ProbOracleComp.lowerWith_map]
  refine ⟨{
    codec := fun _ C => WordCodec.ofDecoder (dec C)
    init := IsPPTOn.finite_cases (tag := PPTParam.corrupted) (by polytime) fun C =>
      isPPTOn_iff_encoded.mp
        (isPPTOn_fixedDyadic (encPPTParam 3) (encFinite (F C).State) (F C).init (hinit C))
    handle := hhandle
    normalize := ComputableInPolyTime.finite_cases
      (tag := fun x : PPTParam 3 × List Bool => x.1.corrupted) (by polytime) fun C =>
        WordCodec.computable_normalize_ofDecoder (dec C)
    growth := fun _ _ => cap
    growth_poly := .const cap
    preserve := fun p _ _ _ hr => by
      obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (hfit p.corrupted v.2).trans (Nat.le_add_left _ _) }, cap, fun _ C s => hfit C s⟩

private theorem exists_fot_boundedCert {M : Type} [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    ∃ (cert : (fot M).PPTCertificate (helperOTPartyPort decM) fotBoolBackPort) (B : ℕ),
      ∀ s, (cert.stateCodec.enc s).length ≤ B := by
  let _ : Finite (OTInput M) := finite_otInput M
  let _ : Finite OTBackdoor := finite_otBackdoor
  have hfinS : Finite (OTState M) := Finite.of_injective
    (fun s : OTState M =>
      (s.senderMsgs.map fun m => (m.m₀, m.m₁), s.receiverChoice, s.delivered, s.aborted))
    fun ⟨m₁, _, _, _⟩ ⟨m₂, _, _, _⟩ h => by
      rcases m₁ with _ | ⟨_, _⟩ <;> rcases m₂ with _ | ⟨_, _⟩ <;> cases h <;> rfl
  let _ : Finite (fot M).State := hfinS
  let _ : Nonempty (OTState M) := ⟨{}⟩
  let decS : Decoder (encFinite (OTState M)) := Decoder.finite (OTState M)
  let backFn (p : OTBackdoor × OTState M) : OTBackdoorReply × OTState M :=
    match p.1 with
    | .query => (.status p.2.status, p.2)
    | .deliver =>
      if p.2.senderMsgs.isSome && p.2.receiverChoice.isSome && !p.2.aborted then
        (.ack, { p.2 with delivered := true })
      else (.ack, p.2)
    | .abort => if !p.2.delivered then (.ack, { p.2 with aborted := true }) else (.ack, p.2)
  refine ⟨{
    stateCodec := WordCodec.ofDecoder decS
    init := (ComputableInPolyTime.const (encIn := encProd encUnary (encFinite (Finset (Fin 3))))
      (encOut := encBits) (encFinite (OTState M) {})).isPPTOn.congr fun _ => by
        change (pure (encFinite (OTState M) {}) : ProbComp (List Bool)).eval =
          (encFinite (OTState M) <$> (pure {} : ProbComp (OTState M))).eval
        rw [map_pure]
    onInput := IdealFunctionality.wordStep_isPPTOn decS
      (fun p : (Fin 3 × OTInput M) × OTState M => fotInput p.1.1 p.1.2 p.2)
      (fun q => (fot M).onInput q.1 q.2) (fun _ _ => rfl) (.of_finite _)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn decS backFn (fot M).onBackdoor
      (fun b s => by
        cases b <;> rcases s with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl)
      (.of_finite _)
    normalize := decS.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card (OTState M)
    growth_poly := .const _
    preserve_onInput := fun _ _ res _ => (length_encFinite_lt res.2).le.trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ res _ =>
      (length_encFinite_lt res.2).le.trans (Nat.le_add_left _ _) },
    Nat.card (OTState M), fun s => (length_encFinite_lt s).le⟩

/-- Fixed-instance uniform strict-PPT certificate for `HelperOT.fot M` over
`(helperOTPartyPort decM, fotBoolBackPort)` for any finite `M` (no `[AddCommGroup M]` or dyadic
hypothesis; not uniform in `Nat.card M`, `#5285`). -/
theorem fot_isPPT_of_fixedFinite {M : Type} [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    (fot M).IsPPT (helperOTPartyPort decM) fotBoolBackPort :=
  let ⟨cert, _, _⟩ := exists_fot_boundedCert decM
  ⟨cert⟩

private theorem exists_helperOTProtocol_boundedCert {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    ∃ (cert : PPTCertificate (helperOTProtocol M) WordInterface.empty
        (WordInterface.protocol (helperOTPartyPort decM) (helperOTNetPort decM))) (B : ℕ),
      ∀ κ C s, ((cert.codec κ C).enc s).length ≤ B := by
  have hU {α : Type} [Fintype α] [Nonempty α] (hc : ∃ k, Fintype.card α = 2 ^ k) :
      OracleComp.QueriesSatisfy IsDyadicDraw (ProbComp.uniform α) :=
    let ⟨k, hk⟩ := hc
    (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (OracleComp.QueriesSatisfy.query ⟨k, (Nat.sub_add_cancel Fintype.card_pos).trans hk⟩)
  let _ : Finite (OTInput M) := finite_otInput M
  let _ : Finite (HelperOTNetQ M) := finite_helperOTNetQ M
  let _ : ∀ q : Empty, Finite (OracleSpec.empty q) := fun q => q.elim
  let _ : ∀ C : Finset (Fin 3), Finite (helperOTProtocol M 0 C).State :=
    fun _ => finite_helperOTState M
  refine exists_fixedFinitePPTCert (fun C => helperOTProtocol M 0 C) WordInterface.empty
    (WordInterface.protocol (helperOTPartyPort decM) (helperOTNetPort decM)) (fun C => ?_)
    (fun C q s => ?_)
  · dsimp only [helperOTProtocol]
    split_ifs
    · exact .pure _
    · exact (hU hdyad).bind fun _ => (hU hdyad).bind fun _ =>
        (hU ⟨1, by simp⟩).bind fun _ => .pure _
  · rcases q with ⟨_, _⟩ | _ <;> exact .pure _

private theorem exists_helperOTSim_boundedCert {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    ∃ (cert : PPTCertificate (helperOTSim M)
        (WordInterface.net (helperOTIdealNetPort decM))
        (WordInterface.net (helperOTRealNetPort decM))) (B : ℕ),
      ∀ κ C s, ((cert.codec κ C).enc s).length ≤ B := by
  obtain ⟨k, hk⟩ := hdyad
  have hto : ∀ n, n = 1 ∨ n + 1 = Fintype.card M → IsDyadicDraw n := by
    rintro n (rfl | h)
    · exact isDyadicDraw_one
    · exact ⟨k, h.trans hk⟩
  let _ : Finite (OTInput M) := finite_otInput M
  let _ : Finite (OTOutput M) := Finite.of_equiv _ (otOutputEquiv M).symm
  let _ : Finite (HelperOTNetQ M) := finite_helperOTNetQ M
  let _ : Finite OTBackdoorReply := finite_otBackdoorReply
  let _ : ∀ C : Finset (Fin 3), Finite (helperOTSim M 0 C).State :=
    fun C => finite_helperOTSim_state M 0 C
  have heq : helperOTSim M = fun _ C => helperOTSim M 0 C :=
    funext fun κ => funext fun C => helperOTSim_eq_zero M κ C
  rw [heq]
  exact exists_fixedFinitePPTCert (fun C => helperOTSim M 0 C)
    (WordInterface.net (helperOTIdealNetPort decM))
    (WordInterface.net (helperOTRealNetPort decM))
    (fun C => (helperOTSim_queriesSatisfy M 0 C).1.mono hto)
    (fun C q s => ((helperOTSim_queriesSatisfy M 0 C).2 q s).mono fun
      | .inl n, h => hto n h
      | .inr _, _ => trivial)

/-- Fixed-instance uniform strict-PPT certificate for `helperOTProtocol M` over
`(helperOTPartyPort decM, helperOTNetPort decM)` when `Fintype.card M` is a power of two (sharp by
`not_helperOTProtocol_isPPT_of_not_dyadic`; not uniform in `Fintype.card M`, `#5285`). -/
theorem helperOTProtocol_isPPT_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    (helperOTProtocol M).IsPPT (helperOTPartyPort decM) (helperOTNetPort decM) :=
  let ⟨cert, _, _⟩ := exists_helperOTProtocol_boundedCert decM hdyad
  ⟨cert⟩

/-- Fixed-instance uniform strict-PPT certificate for `helperOTSim M` over
`(helperOTIdealNetPort decM, helperOTRealNetPort decM)` when `Fintype.card M` is a power of two
(sharp by `not_helperOTSim_isPPT_of_not_dyadic`; not uniform in `Fintype.card M`, `#5285`). -/
theorem helperOTSim_isPPT_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k) :
    (helperOTSim M).IsPPT (helperOTIdealNetPort decM) (helperOTRealNetPort decM) :=
  let ⟨cert, _, _⟩ := exists_helperOTSim_boundedCert decM hdyad
  ⟨cert⟩

/-- Composing `helperOTSim M` with any strict-PPT adversary `A` over an arbitrary control port
`ctl` yields a strict-PPT ideal adversary, with no steadiness or request-cost restriction on `A`
(fixed dyadic `M`, `#5285`). -/
theorem isPPT_compSim_helperOTSim_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
    {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 3 (OTInput M) (OTOutput M) (HelperOTNetQ M) (HelperOTNetR M) Q R}
    (hA : A.IsPPT (helperOTRealNetPort decM) ctl) :
    (compSim (helperOTSim M) A).IsPPT (helperOTIdealNetPort decM) ctl := by
  obtain ⟨certA⟩ := hA
  obtain ⟨certS, B, hB⟩ := exists_helperOTSim_boundedCert decM hdyad
  exact certA.isPPT_comp_of_replyBounded_boundedState certS
    (helperOTSim_isReplyBounded decM) (fun _ => B) (.const B)
    (fun p _ _ y _ => (hB p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Composing `hybridSim (helperOTSim M)` with any strict-PPT outer adversary `A` over arbitrary
outer ports `(party, raw, ctl)` yields a strict-PPT ideal adversary, with no steadiness or
request-cost restriction on `A` (fixed dyadic `M`, `#5285`). -/
theorem isPPT_compSim_hybridSim_helperOTSim_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
    {In Out NetQ NetR Q R : Type}
    (party : WordPort (Fin 3 × In) (Option Out)) (raw : WordPort NetQ NetR) (ctl : WordPort Q R)
    {A : ExecAdversary 3 In Out
      (NetQ ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (NetR ⊕ RoutedNetR (OTOutput M) (HelperOTNetR M)) Q R}
    (hA : A.IsPPT (WordPort.sum party (WordPort.sum raw (helperOTRealNetPort decM))) ctl) :
    (compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (helperOTSim M)) A
      ).IsPPT (WordPort.sum party (WordPort.sum raw (helperOTIdealNetPort decM))) ctl := by
  obtain ⟨certA⟩ := hA
  obtain ⟨certS, B, hB⟩ := exists_helperOTSim_boundedCert decM hdyad
  exact certA.isPPT_comp_of_replyBounded_boundedState
    (certS.hybridSim party raw (helperOTPartyPort decM) (helperOTNetPort decM) fotBoolBackPort)
    ((helperOTSim_isReplyBounded decM).hybridSim party raw) (fun _ => B) (.const B)
    (fun p _ _ y _ => (hB p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Composing any strict-PPT three-party hybrid protocol `ρ` with `helperOTProtocol M` yields a
strict-PPT protocol, with no steadiness or request-cost restriction on `ρ` (fixed dyadic `M`,
`#5285`). -/
theorem compose_helperOTProtocol_isPPT_of_fixedFinite {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hdyad : ∃ k, Fintype.card M = 2 ^ k)
    {In Out NetQ NetR : Type}
    {party : WordPort (Fin 3 × In) (Option Out)} {raw : WordPort NetQ NetR}
    {ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)}
    (hρ : ρ.IsPPT party raw (helperOTPartyPort decM)) :
    (compose ρ (helperOTProtocol M)).IsPPT party
      (WordPort.sum raw (helperOTRealNetPort decM)) := by
  obtain ⟨certρ⟩ := hρ
  obtain ⟨certπ, B, hB⟩ := exists_helperOTProtocol_boundedCert decM hdyad
  exact (certρ.hybridWrap (nq := helperOTRealNetPort decM)).isPPT_comp_of_replyBounded_boundedState
    (certπ.routeCorrupt (WordPort.computable_partyIndex (helperOTInputPort decM)))
    (helperOTProtocol_isReplyBounded decM).routeCorrupt (fun _ => B) (.const B)
    (fun p _ _ y _ => (hB p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Composing any strict-PPT three-party hybrid protocol `ρ` with `(HelperOT.fot M).toProtocol`
yields a strict-PPT protocol for every finite `M` (no `[AddCommGroup M]`, no dyadic hypothesis, and
no steadiness or request-cost restriction on `ρ`; `#5285`). -/
theorem compose_fot_isPPT_of_fixedFinite {M : Type} [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM)
    {In Out NetQ NetR : Type}
    {party : WordPort (Fin 3 × In) (Option Out)} {raw : WordPort NetQ NetR}
    {ρ : HybridProtocol 3 In Out NetQ NetR (OTInput M) (OTOutput M)}
    (hρ : ρ.IsPPT party raw (helperOTPartyPort decM)) :
    (compose ρ (fot M).toProtocol).IsPPT party
      (WordPort.sum raw (helperOTIdealNetPort decM)) := by
  obtain ⟨certρ⟩ := hρ
  obtain ⟨certF, B, hB⟩ := exists_fot_boundedCert decM
  exact (certρ.hybridWrap (nq := helperOTIdealNetPort decM)).isPPT_comp_of_replyBounded_boundedState
    (certF.toProtocol.routeCorrupt (WordPort.computable_partyIndex (helperOTInputPort decM)))
    (fot_isReplyBounded decM).routeCorrupt (fun _ => B) (.const B)
    (fun _ _ _ y _ => (hB y.2).trans (le_max_left _ _))

end Certificates

/-! ### 3. Sharpness of the dyadic cardinality condition -/

section DyadicSharpness

open Classical in
private noncomputable def peekMaskPred {M : Type} [Zero M] :
    RoutedNetR (OTOutput M) (HelperOTNetR M) → Bool
  | .inr (.helperPair (some p)) => decide (p.m₀ = 0)
  | _ => false

private noncomputable def peekMaskEnv (M : Type) [Zero M] :
    Environment 3 (OTInput M) (OTOutput M)
      (RoutedNetQ 3 (OTInput M) (HelperOTNetQ M))
      (RoutedNetR (OTOutput M) (HelperOTNetR M)) := fun _ _ =>
  ProbOracleComp.query (.inr (.inr .deliverH2S)) >>= fun r => pure (peekMaskPred r)

private theorem peekMaskEnv_isPPT {M : Type} [Zero M] [Finite M]
    {encM : M ↪ List Bool} (decM : Decoder encM) :
    (peekMaskEnv M).IsPPT (helperOTPartyPort decM) (helperOTRealNetPort decM) := by
  let _ := finite_helperOTRealNetR M
  let realP := helperOTRealNetPort decM
  let iE := WordInterface.exec (helperOTPartyPort decM) realP
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun p : EnvParam × List Bool => peekMaskPred (realP.replyDecoder.decode p.2))
      (encProd encEnvParam encBits) encBool :=
    (ComputableInPolyTime.of_finite peekMaskPred).comp
      (realP.replyDecoder.computableInPolyTime.comp (.snd encEnvParam encBits))
  refine (iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inr (.inr .deliverH2S) :
      (Fin 3 × OTInput M) ⊕ RoutedNetQ 3 (OTInput M) (HelperOTNetQ M)))
    (k := fun _ w => pure (peekMaskPred (realP.replyDecoder.decode w)))
    (.const _) (.const _) hlim
    (iE.isOraclePPTOn_lowerWith_pure (lim := fun p : EnvParam × List Bool => p.1.replyBound)
      hpost)).congr fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _) ?_
  dsimp only [peekMaskEnv]
  congr 1
  funext r
  change pure (peekMaskPred (realP.replyDecoder.decode (realP.reply r))) = _
  rw [realP.replyDecoder.decode_enc]

private theorem not_isPPT_of_eval_eq_peekMask {M : Type} [AddCommGroup M] [Fintype M]
    (hnd : ¬ ∃ k, Fintype.card M = 2 ^ k) {prog : ℕ → List Bool → ProbComp Bool}
    (hp : IsPPT encBool prog)
    (heq : (prog 0 []).eval =
      (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {0} (peekMaskEnv M) 0 []).eval) :
    False := by
  classical
  have hodd : ∀ m : ℕ, 0 < m → (¬ ∃ k, m = 2 ^ k) → ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hmnd
      by_cases h2 : 2 ∣ m
      · obtain ⟨q, rfl⟩ := h2
        obtain ⟨p, hpp, hp2, hpq⟩ := ih q (by omega) (by omega)
          fun ⟨k, hk⟩ => hmnd ⟨k + 1, by rw [hk, pow_succ']⟩
        exact ⟨p, hpp, hp2, dvd_mul_of_dvd_right hpq 2⟩
      · obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd fun h1 => hmnd ⟨0, h1⟩
        exact ⟨p, hpp, fun h => h2 (h ▸ hpm), hpm⟩
  obtain ⟨p, hpp, hp2, hpm⟩ := hodd (Fintype.card M) Fintype.card_pos hnd
  have hreal : (exec (helperOTProtocol M) (dummyAdversary 3 _ _) {0}
      (peekMaskEnv M) 0 []).eval =
      (PMF.uniformOfFintype M).bind fun r0 => PMF.pure (decide (r0 = 0)) := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    uc_norm [peekMaskEnv, corruptRouter, routeNet, helperOTProtocol, helperOTNetStep, StateT.run,
      Finset.mem_singleton, Fin.reduceEq, decide_true, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform, PMF.bind_const, peekMaskPred]
    refine congrArg _ (funext fun r0 => ?_)
    drop_uniform with _r1
  have hprob : (prog 0 []).eval true = (Fintype.card M : ℝ≥0∞)⁻¹ := by
    rw [heq, hreal, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : M)]
    · simp [PMF.uniformOfFintype_apply]
    · intro r _ hr
      simp [hr]
    · exact fun h => absurd (Finset.mem_univ 0) h
  obtain ⟨_, _, _, machine, _, _, hrun⟩ := hp.on.exists_halting_polyClock
  have htm := congrArg (fun d : PMF (List Bool) => d (encBool true)) (hrun (0, [])).1
  have hmap : ((prog 0 []).eval.map encBool) (encBool true) = (Fintype.card M : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [hprob]
  exact machine.eval_runClosed_apply_ne_inv _ _ (encBool true) hpp hp2 hpm (htm.symm.trans hmap)

/-- When `Fintype.card M` is not a power of two, `helperOTProtocol M` is not strict PPT over
`(helperOTPartyPort decM, helperOTNetPort decM)`: at `C = {0}`, `deliverH2S` reveals a uniform
mask `r₀ : M` hitting `0` with non-dyadic probability `(Fintype.card M)⁻¹`. -/
theorem not_helperOTProtocol_isPPT_of_not_dyadic {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hnd : ¬ ∃ k, Fintype.card M = 2 ^ k) :
    ¬ (helperOTProtocol M).IsPPT (helperOTPartyPort decM) (helperOTNetPort decM) := fun hP =>
  not_isPPT_of_eval_eq_peekMask hnd
    (isPPT_exec (WordPort.computable_partyIndex (helperOTInputPort decM)) hP
      (helperOTProtocol_isReplyBounded decM) (Adversary.isPPT_dummyAdversary 3 _)
      (Machine.isReplyBounded_id (WordInterface.net (helperOTRealNetPort decM)))
      (peekMaskEnv_isPPT decM) {0}) rfl

/-- When `Fintype.card M` is not a power of two, `helperOTSim M` is not strict PPT over
`(helperOTIdealNetPort decM, helperOTRealNetPort decM)`: at `C = {0}`, `eval_exec_helperOT_dummy_eq`
and `fot_isPPT_of_fixedFinite` would produce a closed strict-PPT run outputting `true` with
non-dyadic probability `(Fintype.card M)⁻¹`. -/
theorem not_helperOTSim_isPPT_of_not_dyadic {M : Type} [AddCommGroup M] [Fintype M]
    {encM : M ↪ List Bool} (decM : Decoder encM) (hnd : ¬ ∃ k, Fintype.card M = 2 ^ k) :
    ¬ (helperOTSim M).IsPPT (helperOTIdealNetPort decM) (helperOTRealNetPort decM) := fun hS =>
  not_isPPT_of_eval_eq_peekMask hnd
    (isPPT_exec (WordPort.computable_partyIndex (helperOTInputPort decM))
      (fot_isPPT_of_fixedFinite decM).toProtocol (fot_isReplyBounded decM) hS
      (helperOTSim_isReplyBounded decM) (peekMaskEnv_isPPT decM) {0})
    (eval_exec_helperOT_dummy_eq M {0} (by decide) (peekMaskEnv M) 0 []).symm

end DyadicSharpness

end Cslib.Crypto.Protocols.UC.HelperOT

end
