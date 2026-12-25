/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Pairwise-Embedding and Polynomial-Step Strict-PPT Combinators

Supplies reusable strict-PPT combinators for `Protocol.embedPair` and polynomial-in-request
per-step bounds (`StepPolyBounded`), consumed privately by `AuthGMWMultiParty.AuthGMWWordState`
when certifying `authGMWSubFamilyWord` and `hetSessionRouter` over `(fMultiHComWord, pairwise
fHComMulWord)` (#1212):

* `embedPair_isPPT`: lifts any uniform strict-PPT two-party protocol over
  `(WordPort.party inPort, backPort)` through `Protocol.embedPair` onto distinct parties
  `(p0, p1)` for every fixed `n ≥ 1`.
* `StepPolyBounded` and `StepPolyBounded.mono`: polynomial-in-request upper bound on both reply
  length and encoded-state growth above the current encoded state for a `PPTCertificate`.
* `StepPolyBounded.parFinDep`: lifts uniform `StepPolyBounded` bounds across `parFinDepCert`
  (from `CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession`) with factor `2`.
* `StepPolyBounded.exists_routeCorrupt_ideal`: lifts a strict-PPT ideal functionality with
  linearly reply-bounded `onInput` and `onBackdoor` steps through `PPTCertificate.routeCorrupt`.
* `StepPolyBounded.embedPairRouted`: lifts a statically routed two-party `PPTCertificate` and its
  `StepPolyBounded` certificate through `Protocol.embedPair` for arbitrary port types.

All declarations live in `Cslib.Crypto.Protocols.UC.AuthGMWWordState` in this library's fixed-`n`,
static-corruption, pull-based word-port UC model; no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.StepPolyBounded`: polynomial-in-request reply and
  encoded-state growth predicate on an `OracleSpec.empty` `PPTCertificate`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.embedPair_isPPT`: strict-PPT lifting through
  `Protocol.embedPair`.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.StepPolyBounded.mono`: coefficient and degree
  monotonicity for `StepPolyBounded`.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.StepPolyBounded.parFinDep`: parallel-family lifting
  through `parFinDepCert`.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.StepPolyBounded.exists_routeCorrupt_ideal`:
  `corruptRouter` lifting of a reply-bounded ideal functionality certificate.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.StepPolyBounded.embedPairRouted`: `embedPair` lifting
  of a routed two-party `PPTCertificate` with `StepPolyBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWWordState

open Turing.MultiTapeTM Cslib.Probability

/-- A `PPTCertificate` over `OracleSpec.empty` is `StepPolyBounded cert cK dK` when every lowered
transition produces a reply and next encoded state each at most `cK * (|request q| + 1) ^ dK` bits
above the current encoded state length. -/
abbrev StepPolyBounded {n : ℕ} {ιE : Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E} {iE : WordInterface E}
    (cert : PPTCertificate M WordInterface.empty iE) (cK dK : ℕ) : Prop :=
  ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State)
    (y : E q × (M p.secParam p.corrupted).State),
    y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((M p.secParam p.corrupted).handle q).run s)) →
    (iE.reply q y.1).length ≤
        ((cert.codec p.secParam p.corrupted).enc s).length +
          cK * ((iE.request q).length + 1) ^ dK ∧
      ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
        ((cert.codec p.secParam p.corrupted).enc s).length +
          cK * ((iE.request q).length + 1) ^ dK

/-- `StepPolyBounded` is monotone in its coefficient and degree. -/
theorem StepPolyBounded.mono {n c₁ d₁ c₂ d₂ : ℕ} {ιE : Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E} {iE : WordInterface E}
    {cert : PPTCertificate M WordInterface.empty iE}
    (h : StepPolyBounded cert c₁ d₁) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    StepPolyBounded cert c₂ d₂ := fun p q s y hy => by
  obtain ⟨hr, hs⟩ := h p q s y hy
  have hle : c₁ * ((iE.request q).length + 1) ^ d₁ ≤ c₂ * ((iE.request q).length + 1) ^ d₂ :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  exact ⟨hr.trans (Nat.add_le_add_left hle _), hs.trans (Nat.add_le_add_left hle _)⟩

/-! ### Shared pairwise-embedding parameter, word-remapping, and support helpers -/

private def pairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (p : PPTParam n) : PPTParam 2 :=
  ⟨p.secParam, p.replyBound, pairCorrupt p0 p1 hne p.corrupted⟩

private theorem computable_pairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    ComputableInPolyTime (pairParam p0 p1 hne) (encPPTParam n) (encPPTParam 2) := by
  have hc : ComputableInPolyTime (pairCorrupt p0 p1 hne)
      (encFinite (Finset (Fin n))) (encFinite (Finset (Fin 2))) := .of_finite _
  realize_ppt [pairParam]

private def remapPartyWord {n : ℕ} [NeZero n] {In Out : Type} (inPort : WordPort In Out)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (w : List Bool) : List Bool :=
  let q := (WordPort.party (n := n) inPort).queryDecoder.decode w
  match pairIndex p0 p1 hne q.1 with
  | some role => (WordPort.party (n := 2) inPort).query (role, q.2)
  | none => []

private theorem computable_remapPartyWord {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    ComputableInPolyTime (remapPartyWord inPort p0 p1 hne) encBits encBits := by
  have hdec := (WordPort.party (n := n) inPort).queryDecoder.computableInPolyTime
  refine ((ComputableInPolyTime.fst _ _).comp hdec).finite_cases (branch := fun i w =>
      match pairIndex p0 p1 hne i with
      | some role => (WordPort.party (n := 2) inPort).query
          (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w).2)
      | none => []) fun i => ?_
  cases pairIndex p0 p1 hne i with
  | none => exact .const []
  | some role =>
    exact ((ComputableInPolyTime.const (encIn := encBits) (encOut := encFinEnum (Fin 2)) role).prod
      ((ComputableInPolyTime.snd _ _).comp hdec)).encoding_comp

private theorem length_party2_le_partyN {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) (role : Fin 2) (i : Fin n) (x : In) :
    ((WordPort.party (n := 2) inPort).query (role, x)).length ≤
      ((WordPort.party (n := n) inPort).query (i, x)).length + 2 := by
  have hr : role.val ≤ 1 := by omega
  change (encProd (encFinEnum (Fin 2)) inPort.query (role, x)).length ≤
    (encProd (encFinEnum (Fin n)) inPort.query (i, x)).length + 2
  enc_len [encFinEnum_fin_apply]

private theorem polyBounded_comp_prod {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {g : β → List Bool → ℕ}
    (hg : PolyBounded (fun x : β × List Bool => (encProd eB encBits x).length)
      (fun x => g x.1 x.2))
    {p : α → β} (hp : ComputableInPolyTime p eA eB)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits) :
    PolyBounded (fun x : α × List Bool => (encProd eA encBits x).length)
      (fun x => g (p x.1) (f x.2)) :=
  hg.comp (g := fun x : α × List Bool => (p x.1, f x.2))
    ((hp.comp (.fst eA encBits)).prod (hf.comp (.snd eA encBits))).polyBounded_length

private theorem mem_wordHandle_enc_iff {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    {codec : StateCodec M} {p : PPTParam n} {req : iE.Channel × List Bool}
    {s : (M p.secParam p.corrupted).State} {res : List Bool × List Bool} :
    res ∈ OracleComp.support (wordHandle M iI iE codec p req
        ((codec p.secParam p.corrupted).enc s)) ↔
      ∃ y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
          (((M p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)),
        (iE.reply (iE.decodeQuery req.1 req.2) y.1,
          (codec p.secParam p.corrupted).enc y.2) = res := by
  dsimp only [wordHandle]
  rw [(codec p.secParam p.corrupted).decode_enc, OracleComp.mem_supportWith_map_iff]

private theorem embedPair_dispatch_party {n : ℕ} [NeZero n] {In Out : Type}
    {ιE : Type} {E : ιE → Type} {M : ℕ → Finset (Fin 2) → Machine OracleSpec.empty E}
    {iE₂ : WordInterface E} {chN : Type} [Finite chN]
    (cert : PPTCertificate M WordInterface.empty iE₂)
    (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (ch₂ : iE₂.Channel) (extract wrap : List Bool → List Bool) (silent : List Bool)
    (hex : ComputableInPolyTime extract encBits encBits)
    (hwr : ComputableInPolyTime wrap encBits encBits) :
    let EIn := encHandlerCall (encPPTParam n) (encFinite chN) encBits
    let pN := WordPort.party (n := n) inPort
    IsOraclePPTOn EIn (encProd encBits encBits)
      (fun x : PPTParam n × (chN × List Bool) × List Bool =>
        let p₂ := pairParam p0 p1 hne x.1
        match pairIndex p0 p1 hne (pN.queryDecoder.decode (extract x.2.1.2)).1 with
        | some _ => wordHandle M WordInterface.empty iE₂ cert.codec p₂
            (ch₂, wrap (remapPartyWord inPort p0 p1 hne (extract x.2.1.2))) x.2.2
        | none => pure (silent,
            (cert.codec p₂.secParam p₂.corrupted).enc
              ((cert.codec p₂.secParam p₂.corrupted).decode x.2.2))) := by
  intro EIn pN
  have hp : ComputableInPolyTime (fun x : PPTParam n × (chN × List Bool) × List Bool =>
      pairParam p0 p1 hne x.1) EIn (encPPTParam 2) :=
    (computable_pairParam p0 p1 hne).comp (.fst _ _)
  have hw : ComputableInPolyTime (fun x : PPTParam n × (chN × List Bool) × List Bool =>
      extract x.2.1.2) EIn encBits :=
    hex.comp ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
  have hsw : ComputableInPolyTime (fun x : PPTParam n × (chN × List Bool) × List Bool =>
      x.2.2) EIn encBits := (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have htag := (ComputableInPolyTime.fst _ _).comp (pN.queryDecoder.computableInPolyTime.comp hw)
  have hrem := hwr.comp ((computable_remapPartyWord inPort p0 p1 hne).comp hw)
  refine IsOraclePPTOn.finite_cases htag (branch := fun i x =>
      let p₂ := pairParam p0 p1 hne x.1
      match pairIndex p0 p1 hne i with
      | some _ => wordHandle M WordInterface.empty iE₂ cert.codec p₂
          (ch₂, wrap (remapPartyWord inPort p0 p1 hne (extract x.2.1.2))) x.2.2
      | none => pure (silent,
          (cert.codec p₂.secParam p₂.corrupted).enc
            ((cert.codec p₂.secParam p₂.corrupted).decode x.2.2))) fun i => ?_
  cases pairIndex p0 p1 hne i with
  | none =>
    exact ((ComputableInPolyTime.const silent).prod
      (cert.normalize.comp (hp.prod hsw))).isOraclePPTOn
  | some _ =>
    exact cert.handle.preprocess
      (hp.prod (((ComputableInPolyTime.const ch₂).prod hrem).prod hsw))

private theorem map_lower_optFin2_eq {R S : Type} (lim : ℕ) (o : Option (Fin 2))
    (f : R × S → List Bool × List Bool) (z : R × S)
    (lhs rhs : ProbOracleComp OracleSpec.empty (R × S))
    (h0 : o = none → rhs = pure z) (h1 : ∀ r, o = some r → lhs = rhs) :
    (match (generalizing := false) o with
      | some _ => f <$> ProbOracleComp.lowerWith WordInterface.empty lim lhs
      | none => pure (f z)) =
      f <$> ProbOracleComp.lowerWith WordInterface.empty lim rhs := by
  cases o with
  | none => rw [h0 rfl, ProbOracleComp.lowerWith_pure, map_pure]
  | some r => exact congrArg (f <$> ProbOracleComp.lowerWith WordInterface.empty lim ·) (h1 r rfl)

private theorem pair_handler_ch_pt {n : ℕ} (ch : Type) [Finite ch] :
    ComputableInPolyTime (fun x : PPTParam n × (ch × List Bool) × List Bool => x.2.1.1)
      (encHandlerCall (encPPTParam n) (encFinite ch) encBits) (encFinite ch) :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))

private theorem pair_handler_inr_prep {n : ℕ} {chN ch₂ : Type} [Finite chN] [Finite ch₂]
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (c₂ : ch₂) :
    ComputableInPolyTime
      (fun x : PPTParam n × (chN × List Bool) × List Bool =>
        (pairParam p0 p1 hne x.1, (c₂, x.2.1.2), x.2.2))
      (encHandlerCall (encPPTParam n) (encFinite chN) encBits)
      (encHandlerCall (encPPTParam 2) (encFinite ch₂) encBits) :=
  ((computable_pairParam p0 p1 hne).comp (.fst _ _)).prod (((ComputableInPolyTime.const c₂).prod
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))).prod
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))

private theorem handle_inl_congr {n : ℕ} {In Out NQ NR : Type}
    (M : Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    {q₁ q₂ : Fin n × In} (h : q₁ = q₂) (s : M.State) :
    (M.handle (.inl q₁)).run s = (M.handle (.inl q₂)).run s := h ▸ rfl

private theorem handle_inr_congr {n : ℕ} {In Out NQ NR : Type}
    (M : Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    {q₁ q₂ : NQ} (h : q₁ = q₂) (s : M.State) :
    (M.handle (.inr q₁)).run s = (M.handle (.inr q₂)).run s := h ▸ rfl

private theorem decode_remap_party {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) {p0 p1 : Fin n} {hne : p0 ≠ p1} {w : List Bool} {role : Fin 2}
    (hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1 =
      some role) :
    (WordPort.party (n := 2) inPort).queryDecoder.decode (remapPartyWord inPort p0 p1 hne w) =
      (role, ((WordPort.party (n := n) inPort).queryDecoder.decode w).2) := by
  dsimp only [remapPartyWord]
  rw [hr]
  exact (WordPort.party (n := 2) inPort).queryDecoder.decode_enc _

/-! ### Lifting unrouted two-party protocols through `Protocol.embedPair` -/

private theorem embedPair_preserve {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate π WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort))
    (p : PPTParam n)
    (req : (WordInterface.protocol (WordPort.party (n := n) inPort) backPort).Channel × List Bool)
    (s : (π.embedPair p0 p1 hne p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (π.embedPair p0 p1 hne) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort) backPort)
      (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) p req
      ((cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)).enc s))) :
    res.2.length ≤ ((cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)).enc s).length +
      (cert.growth (pairParam p0 p1 hne p) req.2 +
        cert.growth (pairParam p0 p1 hne p) (remapPartyWord inPort p0 p1 hne req.2)) := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · obtain ⟨y, hy, rfl⟩ := mem_wordHandle_enc_iff.mp hres
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      Protocol.embedPair, StateT.run] at hy
    cases hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1 with
    | none =>
      simp only [hr] at hy
      exact (WordInterface.eq_of_mem_lowerWith_pure hy) ▸ Nat.le_add_right _ _
    | some role =>
      simp only [hr] at hy
      refine (cert.preserve (pairParam p0 p1 hne p)
        (.inl (), remapPartyWord inPort p0 p1 hne w) s _ (mem_wordHandle_enc_iff.mpr ?_)).trans
        (Nat.add_le_add_left (Nat.le_add_left _ _) _)
      exact ⟨y, handle_inl_congr (π p.secParam (pairCorrupt p0 p1 hne p.corrupted))
        (decode_remap_party inPort hr).symm s ▸ hy, rfl⟩
  · exact (cert.preserve (pairParam p0 p1 hne p) (.inr (), w) s res hres).trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)

/-- Lift a uniform strict-PPT two-party protocol through `Protocol.embedPair` for fixed `n ≥ 1`. -/
theorem embedPair_isPPT {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    (hπ : π.IsPPT (WordPort.party inPort) backPort) :
    (π.embedPair p0 p1 hne).IsPPT (WordPort.party inPort) backPort := by
  obtain ⟨cert⟩ := hπ
  let pN := WordPort.party (n := n) inPort
  let iN := WordInterface.protocol pN backPort
  let pp := pairParam p0 p1 hne
  have hpp := computable_pairParam p0 p1 hne
  refine ⟨{
    codec := fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)
    init := cert.init.preprocess hpp
    normalize := cert.normalize.comp ((hpp.comp (.fst _ _)).prod (.snd _ _))
    growth := fun p w => cert.growth (pp p) w + cert.growth (pp p) (remapPartyWord inPort _ _ _ w)
    growth_poly := (polyBounded_comp_prod cert.growth_poly hpp .id').add
      (polyBounded_comp_prod cert.growth_poly hpp (computable_remapPartyWord inPort _ _ _))
    handle := by
      refine IsOraclePPTOn.finite_cases (pair_handler_ch_pt iN.Channel)
        (branch := fun ch x => wordHandle (π.embedPair p0 p1 hne) WordInterface.empty iN
          (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) x.1 (ch, x.2.1.2) x.2.2) ?_
      rintro (⟨⟩ | ⟨⟩)
      · refine (embedPair_dispatch_party cert inPort p0 p1 hne (.inl ()) id id (pN.reply none)
          .id' .id').congr fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => ?_
        dsimp only [wordHandle, iN, pN, WordInterface.protocol, WordInterface.sum,
          WordInterface.net, Protocol.embedPair, pairParam, id_eq, StateT.run]
        cases hr : pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1
        · rfl
        · dsimp only [remapPartyWord]
          rw [hr, (WordPort.party (n := 2) inPort).queryDecoder.decode_enc]
          rfl
      · exact (cert.handle.preprocess (pair_handler_inr_prep p0 p1 hne (.inr ()))).congr
          fun _ _ _ _ => rfl
    preserve := embedPair_preserve inPort backPort p0 p1 hne cert }⟩

/-! ### Lifting routed two-party certificates through `Protocol.embedPair` -/

private theorem routed_embedPair_handle_inl {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : Fin n × In) (s : (π κ (pairCorrupt p0 p1 hne C)).State) :
    ((corruptRouter C (π.embedPair p0 p1 hne κ C)).handle (.inl q)).run s =
      match pairIndex p0 p1 hne q.1 with
      | some role =>
        ((corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).handle
          (.inl (role, q.2))).run s
      | none => pure (none, s) := by
  cases hr : pairIndex p0 p1 hne q.1 with
  | none => by_cases hi : q.1 ∈ C <;> simp [corruptRouter, Protocol.embedPair, hi, hr]
  | some role =>
    have hm : role ∈ pairCorrupt p0 p1 hne C ↔ q.1 ∈ C := by
      rw [mem_pairCorrupt, pairEmb_of_pairIndex_eq_some hr]
    by_cases hi : q.1 ∈ C <;> simp [corruptRouter, Protocol.embedPair, hi, hr, hm]

private theorem routed_embedPair_handle_inr_inl {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : Fin n × In) (s : (π κ (pairCorrupt p0 p1 hne C)).State) :
    ((corruptRouter C (π.embedPair p0 p1 hne κ C)).handle (.inr (.inl q))).run s =
      match pairIndex p0 p1 hne q.1 with
      | some role =>
        ((corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).handle
          (.inr (.inl (role, q.2)))).run s
      | none => pure (.inl none, s) := by
  cases hr : pairIndex p0 p1 hne q.1 with
  | none => by_cases hi : q.1 ∈ C <;> simp [corruptRouter, routeNet, Protocol.embedPair, hi, hr]
  | some role =>
    have hm : role ∈ pairCorrupt p0 p1 hne C ↔ q.1 ∈ C := by
      rw [mem_pairCorrupt, pairEmb_of_pairIndex_eq_some hr]
    by_cases hi : q.1 ∈ C <;> simp [corruptRouter, routeNet, Protocol.embedPair, hi, hr, hm]

private theorem routed_embedPair_step_party {n c d : ℕ} {R S : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (i : Fin n) (bN lim : ℕ)
    (b₂ : Fin 2 → ℕ) (rLen : R → ℕ) (s'Len : S → ℕ) (z : R) (s : S)
    {m : ProbOracleComp OracleSpec.empty (R × S)}
    {m₂ : Fin 2 → ProbOracleComp OracleSpec.empty (R × S)}
    (heq : m = match pairIndex p0 p1 hne i with | some r => m₂ r | none => pure (z, s))
    (hz : rLen z ≤ 1) (hb : ∀ r, b₂ r ≤ bN + 2)
    (hm₂ : ∀ r y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim (m₂ r)) →
      rLen y.1 ≤ s'Len s + c * (b₂ r + 1) ^ d ∧ s'Len y.2 ≤ s'Len s + c * (b₂ r + 1) ^ d)
    {y : R × S} (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim m)) :
    rLen y.1 ≤ s'Len s + (c * 3 ^ d + 1) * (bN + 1) ^ d ∧
      s'Len y.2 ≤ s'Len s + (c * 3 ^ d + 1) * (bN + 1) ^ d := by
  rw [heq] at hy
  cases hr : pairIndex p0 p1 hne i with
  | none =>
    simp only [hr] at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have h1 : 1 ≤ (c * 3 ^ d + 1) * (bN + 1) ^ d :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    dsimp only
    exact ⟨by omega, Nat.le_add_right _ _⟩
  | some role =>
    simp only [hr] at hy
    obtain ⟨h1, h2⟩ := hm₂ role y hy
    have hbr := hb role
    have hpow : (b₂ role + 1) ^ d ≤ 3 ^ d * (bN + 1) ^ d := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) d
    have hsc : c * (b₂ role + 1) ^ d ≤ (c * 3 ^ d + 1) * (bN + 1) ^ d :=
      (Nat.mul_le_mul_left c hpow).trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
    exact ⟨h1.trans (Nat.add_le_add_left hsc _), h2.trans (Nat.add_le_add_left hsc _)⟩

private theorem routed_embedPair_handle_inr_ppt {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate (fun κ C => corruptRouter C (π κ C)) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort)
        (WordPort.sum (WordPort.party inPort) backPort))) :
    let iN := WordInterface.exec (WordPort.party (n := n) inPort)
      (WordPort.sum (WordPort.party (n := n) inPort) backPort)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iN.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => corruptRouter C (π.embedPair p0 p1 hne κ C))
        WordInterface.empty iN (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C))
        x.1 (.inr (), x.2.1.2) x.2.2) := by
  intro iN
  let pN := WordPort.party (n := n) inPort
  let n2 := WordPort.sum (WordPort.party (n := 2) inPort) backPort
  let EIn := encHandlerCall (encPPTParam n) (encFinite iN.Channel) encBits
  have hconsF : ComputableInPolyTime (fun w : List Bool => false :: w) encBits encBits := by
    realize_ppt
  have hL := embedPair_dispatch_party (chN := iN.Channel) cert inPort p0 p1 hne (.inr ())
    List.tail (false :: ·) ((WordPort.sum pN backPort).reply (.inl none))
    ComputableInPolyTime.bitsTail hconsF
  have hhd : ComputableInPolyTime (fun x : PPTParam n × (iN.Channel × List Bool) × List Bool =>
      x.2.1.2.headD false) EIn encBool := by unfold EIn encHandlerCall; realize_ppt
  refine (IsOraclePPTOn.cond hhd
    (cert.handle.preprocess (pair_handler_inr_prep p0 p1 hne (.inr ()))) hL).congr
    fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
  dsimp only [wordHandle, iN, WordInterface.exec, WordInterface.protocol, WordInterface.sum,
    WordInterface.net, WordPort.sum, Decoder.sum, pairParam]
  cases w.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let q := pN.queryDecoder.decode w.tail
    let c2 := cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)
    have hh := routed_embedPair_handle_inr_inl p0 p1 hne π p.secParam p.corrupted q (c2.decode sw)
    refine map_lower_optFin2_eq p.replyBound (pairIndex p0 p1 hne q.1)
      (fun r => ((WordPort.sum pN backPort).reply r.1, c2.enc r.2))
      (.inl none, c2.decode sw) _ _ (fun hr => hh.trans (by rw [hr]; rfl)) fun role hr => ?_
    have hd : n2.queryDecoder.decode (false :: remapPartyWord inPort p0 p1 hne w.tail) =
        .inl (role, q.2) := by
      dsimp only [remapPartyWord]; rw [hr]; exact n2.queryDecoder.decode_enc (.inl (role, q.2))
    exact (handle_inr_congr (corruptRouter (pairCorrupt p0 p1 hne p.corrupted)
      (π p.secParam (pairCorrupt p0 p1 hne p.corrupted))) hd _).trans (hh.trans (by rw [hr])).symm
  · rfl

private theorem routed_embedPair_handle_ppt {n : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    (cert : PPTCertificate (fun κ C => corruptRouter C (π κ C)) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort)
        (WordPort.sum (WordPort.party inPort) backPort))) :
    let iN := WordInterface.exec (WordPort.party (n := n) inPort)
      (WordPort.sum (WordPort.party (n := n) inPort) backPort)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iN.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => corruptRouter C (π.embedPair p0 p1 hne κ C))
        WordInterface.empty iN (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C))
        x.1 x.2.1 x.2.2) := by
  refine IsOraclePPTOn.finite_cases (pair_handler_ch_pt _) (branch := fun ch x => wordHandle
    (fun κ C => corruptRouter C (π.embedPair p0 p1 hne κ C)) WordInterface.empty _
    (fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)) x.1 (ch, x.2.1.2) x.2.2) ?_
  rintro (⟨⟩ | ⟨⟩)
  · refine (embedPair_dispatch_party cert inPort p0 p1 hne (.inl ()) id id
      ((WordPort.party (n := n) inPort).reply none) .id' .id').congr
      fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
    let c2 := cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)
    let q := (WordPort.party (n := n) inPort).queryDecoder.decode w
    have hh := routed_embedPair_handle_inl p0 p1 hne π p.secParam p.corrupted q (c2.decode sw)
    exact map_lower_optFin2_eq p.replyBound (pairIndex p0 p1 hne q.1)
      (fun r => ((WordPort.party (n := n) inPort).reply r.1, c2.enc r.2))
      (none, c2.decode sw) _ _ (fun hr => hh.trans (by rw [hr]; rfl)) fun role hr =>
      (handle_inl_congr (corruptRouter (pairCorrupt p0 p1 hne p.corrupted)
        (π p.secParam (pairCorrupt p0 p1 hne p.corrupted))) (decode_remap_party inPort hr) _).trans
        (hh.trans (by rw [hr]; rfl)).symm
  · exact routed_embedPair_handle_inr_ppt inPort backPort p0 p1 hne cert

private theorem routed_embedPair_step_le {n c d : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    {cert : PPTCertificate (fun κ C => corruptRouter C (π κ C)) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort)
        (WordPort.sum (WordPort.party inPort) backPort))}
    (hc : StepPolyBounded cert c d) (p : PPTParam n) q s y
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((corruptRouter p.corrupted (π.embedPair p0 p1 hne p.secParam p.corrupted)).handle
        q).run s))) :
    let iN := WordInterface.exec (WordPort.party (n := n) inPort)
      (WordPort.sum (WordPort.party (n := n) inPort) backPort)
    let cod := cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)
    (iN.reply q y.1).length ≤ (cod.enc s).length + (c * 3 ^ d + 1) * ((iN.request q).length + 1) ^ d
      ∧ (cod.enc y.2).length ≤
        (cod.enc s).length + (c * 3 ^ d + 1) * ((iN.request q).length + 1) ^ d := by
  let cod := cert.codec p.secParam (pairCorrupt p0 p1 hne p.corrupted)
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · exact routed_embedPair_step_party p0 p1 hne i _ p.replyBound _
      (fun r => ((WordPort.party (n := n) inPort).reply r).length) (fun s' => (cod.enc s').length)
      none s (routed_embedPair_handle_inl p0 p1 hne π p.secParam p.corrupted (i, x) s)
      (by simp [WordPort.party]) (fun r => length_party2_le_partyN inPort r i x)
      (fun r y' hy' => hc (pairParam p0 p1 hne p) (.inl (r, x)) s y' hy') hy
  · exact routed_embedPair_step_party p0 p1 hne i _ p.replyBound _
      (fun r => ((WordPort.sum (WordPort.party (n := n) inPort) backPort).reply r).length)
      (fun s' => (cod.enc s').length) (.inl none) s
      (routed_embedPair_handle_inr_inl p0 p1 hne π p.secParam p.corrupted (i, x) s)
      (by simp [WordPort.sum, WordPort.party])
      (fun r => Nat.add_le_add_right (length_party2_le_partyN inPort r i x) 1)
      (fun r y' hy' => hc (pairParam p0 p1 hne p) (.inr (.inl (r, x))) s y' hy') hy
  · obtain ⟨h1, h2⟩ := hc (pairParam p0 p1 hne p) (.inr (.inr bq)) s y hy
    have hsc := Nat.mul_le_mul_right (((true :: backPort.query bq).length + 1) ^ d)
      (Nat.le_succ_of_le (Nat.le_mul_of_pos_right c (Nat.pow_pos (n := d) (by decide : 0 < 3))))
    exact ⟨h1.trans (Nat.add_le_add_left hsc _), h2.trans (Nat.add_le_add_left hsc _)⟩

/-- Lift a statically routed two-party `PPTCertificate` with `StepPolyBounded cert c d` through
`Protocol.embedPair`, preserving polynomial per-step reply and state-growth bounds. -/
theorem StepPolyBounded.embedPairRouted {n c d : ℕ} [NeZero n] {In Out NQ NR : Type}
    (inPort : WordPort In Out) (backPort : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ NR}
    {cert : PPTCertificate (fun κ C => corruptRouter C (π κ C)) WordInterface.empty
      (WordInterface.protocol (WordPort.party inPort)
        (WordPort.sum (WordPort.party inPort) backPort))}
    (hc : StepPolyBounded cert c d) :
    ∃ cert' : PPTCertificate (fun κ C => corruptRouter C (π.embedPair p0 p1 hne κ C))
        WordInterface.empty
        (WordInterface.exec (WordPort.party inPort)
          (WordPort.sum (WordPort.party inPort) backPort)),
      StepPolyBounded cert' (c * 3 ^ d + 1) d := by
  let pN := WordPort.party (n := n) inPort
  let nN := WordPort.sum pN backPort
  let iN := WordInterface.exec pN nN
  let c' := c * 3 ^ d + 1
  have hpp := computable_pairParam p0 p1 hne
  have hstep := routed_embedPair_step_le inPort backPort p0 p1 hne hc
  have hbase : PolyBounded
      (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => (pN.query (pN.queryDecoder.decode x.2)).length +
        (nN.query (nN.queryDecoder.decode x.2)).length + 1) :=
    ((pN.queryDecoder.computableInPolyTime.polyBounded_length.add
      nN.queryDecoder.computableInPolyTime.polyBounded_length).comp (g := Prod.snd)
      (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length).add (.const 1)
  refine ⟨{
    codec := fun κ C => cert.codec κ (pairCorrupt p0 p1 hne C)
    init := cert.init.preprocess hpp
    handle := routed_embedPair_handle_ppt inPort backPort p0 p1 hne cert
    normalize := cert.normalize.comp ((hpp.comp (.fst _ _)).prod (.snd _ _))
    growth := fun _ w => c' * ((pN.query (pN.queryDecoder.decode w)).length +
      (nN.query (nN.queryDecoder.decode w)).length + 1) ^ d
    growth_poly := (PolyBounded.const c').mul (hbase.pow d)
    preserve := fun p req s res hres => by
      obtain ⟨y, hy, rfl⟩ := mem_wordHandle_enc_iff.mp hres
      have hb := (hstep p (iN.decodeQuery req.1 req.2) s y hy).2
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
      · exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c'
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) 1) d)) _)
      · exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c'
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_left _ _) 1) d)) _) },
    hstep⟩

/-! ### Ideal-functionality routing and dependent parallel-family lifting -/

private theorem mem_support_of_lower_sample {α : Type} {lim : ℕ} {m : ProbComp α} {y : α}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (ProbOracleComp.sample m))) : y ∈ OracleComp.support m := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
    ProbOracleComp.support_sample] at h
  exact (ProbComp.support_eval m) ▸ h

/-- A strict-PPT ideal functionality whose supported `onInput` and `onBackdoor` replies grow by at
most `cR * (|request| + 1)` induces a `StepPolyBounded` certificate under `corruptRouter`. -/
theorem StepPolyBounded.exists_routeCorrupt_ideal {n cR : ℕ} [NeZero n]
    {In Out BackQ BackR : Type} {F : IdealFunctionality n In Out BackQ BackR}
    {inPort : WordPort In Out} {backPort : WordPort BackQ BackR}
    (hF : F.IsPPT (WordPort.party inPort) backPort)
    (hin : ∀ i x s y, y ∈ OracleComp.support (F.onInput i x s) →
      ((WordPort.party (n := n) inPort).reply y.1).length ≤
        cR * (((WordPort.party (n := n) inPort).query (i, x)).length + 1))
    (hbk : ∀ bq s y, y ∈ OracleComp.support (F.onBackdoor bq s) →
      (backPort.reply y.1).length ≤ cR * ((backPort.query bq).length + 1)) :
    ∃ (c d : ℕ) (cert : PPTCertificate (fun κ C => corruptRouter C (F.toProtocol κ C))
        WordInterface.empty
        (WordInterface.exec (WordPort.party inPort)
          (WordPort.sum (WordPort.party inPort) backPort))),
      StepPolyBounded cert c d := by
  obtain ⟨fc⟩ := hF
  obtain ⟨a0, d0, ha0⟩ := fc.growth_poly.exists_le
  let pN := WordPort.party (n := n) inPort
  let cert := fc.toProtocol.routeCorrupt (WordPort.computable_partyIndex inPort)
  let i0 := WordInterface.exec pN (WordPort.sum pN backPort)
  refine ⟨2 * a0 + cR + 2, d0 + 1, cert, fun p q s y hy => ?_⟩
  let r := (i0.request q).length + 1
  have hrep : (i0.reply q y.1).length ≤ (cR + 2) * r := by
    have htag : ∀ {a b : ℕ}, a ≤ cR * (b + 1) → a + 1 ≤ (cR + 2) * (b + 1 + 1) :=
      fun {_ b} h => by
        have : cR * (b + 1) ≤ cR * (b + 1 + 1) := Nat.mul_le_mul_left cR (Nat.le_succ (b + 1))
        simp only [Nat.add_mul]; omega
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
    · by_cases hi : i ∈ p.corrupted
      · simp only [corruptRouter_handle_inl_of_mem _ _ hi] at hy
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
        change (pN.reply none).length ≤ (cR + 2) * r
        simp only [pN, WordPort.party, encOption_none, List.length_nil]
        exact Nat.zero_le _
      · simp only [corruptRouter_handle_inl_of_notMem _ _ hi] at hy
        exact (hin i x s y (mem_support_of_lower_sample hy)).trans
          (Nat.mul_le_mul_right _ (by omega))
    · by_cases hi : i ∈ p.corrupted
      · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hy
        have hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
            (Prod.map Sum.inl id <$> ProbOracleComp.sample (F.onInput i x s))) :=
          (StateT.run_map Sum.inl
            ((F.toProtocol p.secParam p.corrupted).handle (.inl (i, x))) s) ▸ hy
        rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy'
        obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
        exact htag (hin i x s z (mem_support_of_lower_sample hz))
      · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hy
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
        change (false :: pN.reply none).length ≤ (cR + 2) * r
        simp only [pN, WordPort.party, encOption_none, List.length_cons, List.length_nil]
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    · have hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (Prod.map Sum.inr id <$> ProbOracleComp.sample (F.onBackdoor bq s))) :=
        (StateT.run_map Sum.inr (F.toProtocol p.secParam p.corrupted |>.handle (.inr bq)) s) ▸ hy
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy'
      obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
      exact htag (hbk bq s z (mem_support_of_lower_sample hz))
  have hpres := cert.preserve p (i0.channel q, i0.request q) s
    (i0.reply q y.1, (cert.codec p.secParam p.corrupted).enc y.2)
    (mem_wordHandle_enc_iff.mpr (by rw [i0.decodeQuery_request q]; exact ⟨y, hy, rfl⟩))
  have hg1 : fc.growth (i0.request q) ≤ a0 * r ^ d0 := ha0 _
  have hg2 : fc.growth (i0.request q).tail ≤ a0 * r ^ d0 :=
    (ha0 _).trans (Nat.mul_le_mul_left a0
      (Nat.pow_le_pow_left (by simp only [List.length_tail, r]; omega) d0))
  refine ⟨hrep.trans ((Nat.mul_le_mul (by omega)
      (Nat.le_self_pow (Nat.succ_ne_zero d0) r)).trans (Nat.le_add_left _ _)),
    hpres.trans (Nat.add_le_add_left ?_ _)⟩
  change fc.growth (i0.request q) + fc.growth (i0.request q).tail ≤ (2 * a0 + cR + 2) * r ^ (d0 + 1)
  calc fc.growth (i0.request q) + fc.growth (i0.request q).tail
      ≤ 2 * a0 * r ^ d0 := by rw [Nat.mul_assoc, two_mul]; exact Nat.add_le_add hg1 hg2
    _ ≤ (2 * a0 + cR + 2) * r ^ (d0 + 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d0))

/-- Lift uniform `StepPolyBounded` bounds across `parFinDepCert` at twice the coefficient. -/
theorem StepPolyBounded.parFinDep {n m c d : ℕ} {ι : Fin m → Type}
    {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    {certs : (j : Fin m) → PPTCertificate (M j) WordInterface.empty (iE j)}
    (h : ∀ j, StepPolyBounded (certs j) c d) :
    StepPolyBounded (parFinDepCert certs) (2 * c) d := fun p ⟨j, qj⟩ s y hy => by
  rw [show ((SSP.parFinDep fun k => M k p.secParam p.corrupted).handle ⟨j, qj⟩).run s = _ from
      SSP.parFinDep_handle (fun k => M k p.secParam p.corrupted) j qj s,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy
  obtain ⟨yj, hyj, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨hr, hs⟩ := h j p qj (s j) yj hyj
  rw [parFinDepCert_codec]
  let cs := fun k => (certs k).codec p.secParam p.corrupted
  have hent : ((cs j).enc (s j)).length ≤ ((finPiCodec cs).enc s).length := by
    change ((cs j).enc (s j)).length ≤ (encFinFn m encBits fun k => (cs k).enc (s k)).length
    rw [length_encFinFn]
    simp only [encBits_apply]
    have hsj : 2 * ((cs j).enc (s j)).length + 1 ≤
        ∑ k : Fin m, (2 * ((cs k).enc (s k)).length + 1) :=
      Finset.single_le_sum (f := fun k => 2 * ((cs k).enc (s k)).length + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have h2 : c * (((iE j).request qj).length + 1) ^ d ≤
      2 * c * (((iE j).request qj).length + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hr.trans (Nat.add_le_add hent h2),
    (length_finPiCodec_update_le cs s j yj.2 hs).trans (by rw [Nat.mul_assoc]; exact le_rfl)⟩

end Cslib.Crypto.Protocols.UC.AuthGMWWordState

end
