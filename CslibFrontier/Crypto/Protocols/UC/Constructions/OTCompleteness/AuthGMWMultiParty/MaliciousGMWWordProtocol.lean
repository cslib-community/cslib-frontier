/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCompose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Malicious `n`-Party Word-State GMW Protocol over `(fMultiHComWord, fHComMulWord)`

Composes the authenticated-wire-share hybrid protocol `maliciousGMWAuthHybrid`
(`MaliciousGMW.Hybrid`) with the compiled word-state `fAuthGMW` realization
`authGMWWordProtocol` (`AuthGMWMultiParty.AuthGMWWordState`) at capacity
`gmwCap n wIn wOut C = fun _ => gmwCapVal n wIn wOut C` (`#1212`).

## Model boundary

* This module constructs an **intermediate fixed-circuit** (`C`), **fixed-rank** (`n`, with
  `n ≥ 1` via `[NeZero n]` for strict-PPT word certification), **static-corruption**,
  pull-based word-port UC composition in this library's execution model (`#1212`, `#5285`).
* It inherits `authGMWHybridWord`'s synchronous-barrier, circuit-`C`-dependent branching,
  implicit-relay, and shared-transcript stand-ins (`AuthGMWWordState.lean`), as well as the
  fixed-instance, non-circuit-uniform `Decoder.finite` / `ComputableInPolyTime.of_finite` PPT
  witnesses from `maliciousGMWAuthHybrid_handle_isOraclePPT` (`MaliciousGMW.SimStep`,
  scaling with `2 ^ n`).
* `maliciousGMWWordProtocol_isPPT` establishes strict PPT (`Protocol.IsPPT`) in the library's
  word-port model only. `realizes_maliciousGMWWord_of_syncBarrier` transfers the call-bounded
  statistical `Realizes` (`Emulates`) theorem of `maliciousGMWProtocolOfHComMul`
  (`AuthGMWCompose.lean`), **not** computational strict-PPT `EmulatesOn`. No distributed,
  party-local, circuit-uniform, or ITM UC ([Canetti2020]) claim is made.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordNetPort`: binary word port for the exposed network
  interface of `maliciousGMWWordProtocol` (`Unit` outer channel alongside `authGMWRealNetPort n`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol`: composition of
  `maliciousGMWAuthHybrid n wIn wOut C` with `authGMWWordProtocol n (gmwCap n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocolPoly`: explicit call-budget polynomial
  parameterized by the subroutine `fHComMulWord` call budget.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol_isPPT`: strict-PPT (`Protocol.IsPPT`)
  certificate over `(sfePartyPort n wIn wOut, maliciousGMWWordNetPort n)` for every fixed
  `n ≥ 1` (`[NeZero n]`) and fixed Boolean circuit `C`.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWWordProtocol_eq`: exact UC execution
  distribution equality between `maliciousGMWWordProtocol` and `maliciousGMWProtocolOfHComMul`
  for all adversaries, corruption sets, environments, security parameters, and auxiliary inputs.
* `Cslib.Crypto.Protocols.UC.authGMWHybridWord_polyBounded`,
  `Cslib.Crypto.Protocols.UC.fMultiHComWord_polyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol_polyBounded_of_fHComMulWord`: call-bounded
  budgets for `authGMWHybridWord` and `fMultiHComWord` (and for `maliciousGMWWordProtocol` given
  an `fHComMulWord` call budget; `fHComMulWord` is not `@[expose]` outside `HComMulWordState`).
* `Cslib.Crypto.Protocols.UC.emulates_maliciousGMWWordProtocol`,
  `Cslib.Crypto.Protocols.UC.emulates_maliciousGMWProtocolOfHComMul_of_word`,
  `Cslib.Crypto.Protocols.UC.realizes_maliciousGMWWord_of_syncBarrier`: exact `0`-error
  emulation between `maliciousGMWWordProtocol` and `maliciousGMWProtocolOfHComMul`, and
  statistical call-bounded realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)` within
  the synchronous-barrier stand-in model.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3:
  static-corruption UC execution and composition context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  ideal SFE (`fsfe`).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3: multi-party malicious GMW compiler.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM Polynomial
open scoped NNReal

/-! ### Definitions -/

section Definitions

/-- Binary network word port for `maliciousGMWWordProtocol n wIn wOut C` (`[NeZero n]`), pairing
`maliciousGMWAuthHybrid`'s trivial `Unit` network port with `authGMWRealNetPort n`. -/
noncomputable abbrev maliciousGMWWordNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n)

/-- Intermediate fixed-circuit (`C`), static-corruption word-state `MaliciousGMW` protocol over
`(fMultiHComWord, fHComMulWord)`, composing `maliciousGMWAuthHybrid` with `authGMWWordProtocol` at
fixed circuit capacity `gmwCap n wIn wOut C = fun _ => gmwCapVal n wIn wOut C`. Inherits
`authGMWHybridWord`'s synchronous-barrier, circuit-branching, implicit-relay, and shared-transcript
stand-ins (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) :=
  UC.compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocol n (gmwCap n wIn wOut C))

/-- Explicit polynomial call-count bound for `maliciousGMWWordProtocol n wIn wOut C`,
parameterized by the subroutine call budget `pMul` of `fHComMulWord`. -/
@[expose] noncomputable def maliciousGMWWordProtocolPoly (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (pMul : Polynomial ℕ) :
    Polynomial ℕ :=
  let pSub : Polynomial ℕ :=
    (Polynomial.C (authGMWHybridBudget n) + 1) * (Polynomial.C (pairCount n + 1) * pMul + 1) +
      Polynomial.C (pairCount n + 1) * pMul
  (Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) * (pSub + 1) + pSub

end Definitions

/-! ### Strict-PPT word certification (`maliciousGMWWordProtocol_isPPT`) -/

section StrictPPT

private noncomputable def maliciousGMWAuthHybridCertLocal (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) where
  codec _ _ := WordCodec.ofDecoder (Decoder.finite (Fin n → Bool))
  init := (ComputableInPolyTime.const
    ((WordCodec.ofDecoder (Decoder.finite (Fin n → Bool))).enc (fun _ => false))).isPPTOn
  handle := maliciousGMWAuthHybrid_handle_isOraclePPT n wIn wOut C
  normalize := WordCodec.computable_normalize_ofDecoder (Decoder.finite (Fin n → Bool))
  growth _ _ := Nat.card (Fin n → Bool)
  growth_poly := PolyBounded.const _
  preserve _ _ _ _ h := by
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact (length_encFinite_lt (α := Fin n → Bool) _).le.trans (Nat.le_add_left _ _)

private theorem lowerWith_empty_eq_zero {α : Type} (b : ℕ)
    (prog : ProbOracleComp OracleSpec.empty α) :
    ProbOracleComp.lowerWith WordInterface.empty b prog =
      ProbOracleComp.lowerWith WordInterface.empty 0 prog := by
  simp only [ProbOracleComp.lowerWith]
  congr 1
  funext q
  exact Empty.elim q

private theorem mem_wordHandle_of_lower {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (cert : PPTCertificate M iI iE) (p : PPTParam n) (q : ιE)
    (s : (M p.secParam p.corrupted).State) {y : E q × (M p.secParam p.corrupted).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
      (((M p.secParam p.corrupted).handle q).run s))) :
    (iE.reply q y.1, (cert.codec p.secParam p.corrupted).enc y.2) ∈
      OracleComp.support (wordHandle M iI iE cert.codec p (iE.channel q, iE.request q)
        ((cert.codec p.secParam p.corrupted).enc s)) := by
  dsimp only [wordHandle]
  rw [(cert.codec p.secParam p.corrupted).decode_enc, iE.decodeQuery_request]
  exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩

private theorem empty_handle_bounds {n : ℕ} {ιJ : Type} {J : ιJ → Type}
    {D : ℕ → Finset (Fin n) → Machine OracleSpec.empty J} {iJ : WordInterface J}
    (d : PPTCertificate D WordInterface.empty iJ) :
    ∃ cD dD cDG dDG : ℕ, 1 ≤ cD ∧ 1 ≤ dD ∧ 1 ≤ cDG ∧ 1 ≤ dDG ∧
      ∀ (p : PPTParam n) (q : ιJ) (s : (D p.secParam p.corrupted).State)
        (y : J q × (D p.secParam p.corrupted).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((D p.secParam p.corrupted).handle q).run s)) →
        (iJ.reply q y.1).length ≤ gluePoly cD dD
            (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iJ.Channel +
              2 * (iJ.request q).length + ((d.codec p.secParam p.corrupted).enc s).length + 8) ∧
          ((d.codec p.secParam p.corrupted).enc y.2).length ≤
            ((d.codec p.secParam p.corrupted).enc s).length + gluePoly cDG dDG
              (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + (iJ.request q).length + 6) := by
  obtain ⟨cD, dD, cDG, dDG, hcD, hdD, hcDG, hdDG, hact⟩ := d.exists_handle_activation_bounds
  refine ⟨cD, dD, cDG, dDG, hcD, hdD, hcDG, hdDG, fun p q s y hy => ?_⟩
  let p₀ : PPTParam n := ⟨p.secParam, 0, p.corrupted⟩
  have hy0 : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p₀.replyBound
      (((D p₀.secParam p₀.corrupted).handle q).run s)) := by
    rwa [← lowerWith_empty_eq_zero p.replyBound]
  have hmem := mem_wordHandle_of_lower d p₀ q s hy0
  obtain ⟨-, -, hrep, hgrow⟩ := hact p₀ (iJ.channel q) (iJ.request q)
    ((d.codec p.secParam p.corrupted).enc s)
  have hpre := d.preserve p₀ (iJ.channel q, iJ.request q) s _ hmem
  exact ⟨(hrep _ hmem).1, hpre.trans (Nat.add_le_add_left hgrow _)⟩

private theorem queriesSatisfy_of_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : ι → Prop} {m : OracleComp spec α} {g : α → OracleComp spec β}
    (h : OracleComp.QueriesSatisfy p (m >>= g)) :
    OracleComp.QueriesSatisfy p m ∧ ∀ a ∈ m.support, OracleComp.QueriesSatisfy p (g a) := by
  induction m with
  | pure a => exact ⟨.pure a, fun _ ha => by simpa [OracleComp.support] using ha ▸ h⟩
  | liftBind q cont ih =>
    have hstep := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    refine ⟨OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hstep.1, fun x => (ih x (hstep.2 x)).1⟩,
      fun a ha => ?_⟩
    obtain ⟨x, -, hxa⟩ := OracleComp.mem_supportWith_bind_iff.mp
      (show a ∈ (OracleComp.query q >>= cont).support from ha)
    exact (ih x (hstep.2 x)).2 a hxa

private theorem queriesSatisfy_query_bind_iff {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p : ι → Prop} {q : ι} {cont : spec q → OracleComp spec α} :
    OracleComp.QueriesSatisfy p (OracleComp.query q >>= cont) ↔
      p q ∧ ∀ a, OracleComp.QueriesSatisfy p (cont a) :=
  OracleComp.QueriesSatisfy.liftBind_iff

private theorem queriesSatisfy_of_lowerWith_party {n Q : ℕ} [NeZero n] {α : Type}
    (prog : ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) α)
    (h : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun cw => cw.2.length ≤ Q)
      (ProbOracleComp.lowerWith (WordInterface.net (authGMWPartyPort n)) 4 prog)) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun jq => ((authGMWPartyPort n).query jq).length ≤ Q) prog := by
  induction prog using ProbOracleComp.induction with
  | pure _ => exact .pure _
  | sample_bind j cont ih =>
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] at h
    refine queriesSatisfy_query_bind_iff.mpr ⟨trivial, fun u => ih u ?_⟩
    exact (queriesSatisfy_of_bind h).2 u (by simp [ProbOracleComp.support_sample])
  | query_bind jq cont ih =>
    rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query] at h
    have hsplit := queriesSatisfy_of_bind h
    have hroot : ((authGMWPartyPort n).query jq).length ≤ Q := by
      have hq := (OracleComp.queriesSatisfy_map_iff _ _).mp hsplit.1
      have hq' := (OracleComp.queriesSatisfy_map_iff _ _).mp hq
      exact (queriesSatisfy_query_bind_iff.mp hq').1
    refine queriesSatisfy_query_bind_iff.mpr ⟨hroot, fun r => ih r (hsplit.2 r ?_)⟩
    exact WordInterface.mem_support_decodeReply_query
      (WordInterface.net (authGMWPartyPort n)) jq r (length_authGMWPartyPort_reply_le n r) _

private theorem queriesSatisfy_and {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p q : ι → Prop} {m : OracleComp spec α}
    (hp : OracleComp.QueriesSatisfy p m) (hq : OracleComp.QueriesSatisfy q m) :
    OracleComp.QueriesSatisfy (fun x => p x ∧ q x) m := by
  induction m with
  | pure _ => exact .pure _
  | liftBind op cont ih =>
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at hp hq ⊢
    exact ⟨⟨hp.1, hq.1⟩, fun a => ih a (hp.2 a) (hq.2 a)⟩

private theorem exists_maliciousGMWAuthHybrid_queryLen_le (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ∃ Q_hyb : ℕ, ∀ (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) (st : Fin n → Bool),
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => False) fun jq => ((authGMWPartyPort n).query jq).length ≤ Q_hyb)
        ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st) := by
  let cert := maliciousGMWAuthHybridCertLocal n wIn wOut C
  obtain ⟨cA, dA, _, _, _, _, _, _, hact⟩ := cert.exists_handle_activation_bounds
  let iE := WordInterface.protocol (sfePartyPort n wIn wOut)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)
  have : Finite (SFEInput (BitString wIn)) := finite_sfeInput wIn
  let _ : Fintype ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) := Fintype.ofFinite _
  let R_max : ℕ := Finset.univ.sup fun q => (iE.request q).length
  let p_a : PPTParam n := ⟨0, 4, ∅⟩
  let Q_hyb : ℕ := gluePoly cA dA
    (4 * 0 + 4 * 4 + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iE.Channel +
      2 * R_max + Nat.card (Fin n → Bool) + 8)
  refine ⟨Q_hyb, fun q st => ?_⟩
  let st0 : (maliciousGMWAuthHybrid n wIn wOut C 0 ∅).State := st
  have hq0 := queriesSatisfy_maliciousGMWAuthHybridHandle n wIn wOut C q st
  have hqs := (hact p_a (iE.channel q) (iE.request q) ((cert.codec 0 ∅).enc st0)).2.1
  have hwh : wordHandle (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n)) iE cert.codec p_a (iE.channel q, iE.request q)
      ((cert.codec 0 ∅).enc st0) =
      (fun res => (iE.reply q res.1, (cert.codec 0 ∅).enc res.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (authGMWPartyPort n)) 4
          ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st0) := by
    dsimp only [wordHandle, p_a]
    rw [(cert.codec 0 ∅).decode_enc st0, iE.decodeQuery_request]
    rfl
  rw [hwh] at hqs
  dsimp only [ProbOracleComp.QueriesSatisfy] at hqs
  rw [OracleComp.queriesSatisfy_map_iff] at hqs
  have hmono : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun cw => cw.2.length ≤ Q_hyb)
      (ProbOracleComp.lowerWith (WordInterface.net (authGMWPartyPort n)) 4
        ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st0)) :=
    hqs.mono fun cw hcw => by
      rcases cw with k | ⟨ch, w⟩
      · exact hcw
      · refine hcw.trans (gluePoly_mono_right cA dA ?_)
        have hr : ((WordInterface.protocol (sfePartyPort n wIn wOut)
            (WordPort.ofDecoder Decoder.unit Decoder.unit)).request q).length ≤ R_max :=
          Finset.le_sup (f := fun x => (iE.request x).length) (Finset.mem_univ q)
        have hs : ((cert.codec 0 ∅).enc st0).length ≤ Nat.card (Fin n → Bool) :=
          (length_encFinite_lt (α := Fin n → Bool) st0).le
        dsimp only [p_a, iE]
        omega
  have hlen := queriesSatisfy_of_lowerWith_party
    ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st) hmono
  refine (queriesSatisfy_and hq0 hlen).mono fun op ⟨h1, h2⟩ => ?_
  cases op <;> assumption

private theorem exists_subNet_reqLen_poly (n : ℕ) [NeZero n] :
    ∃ cQ dQ : ℕ, 1 ≤ cQ ∧ 1 ≤ dQ ∧ ∀ w : List Bool,
      ∀ sq : RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n),
        (maliciousGMWWordNetPort n).queryDecoder.decode w = .inr sq →
        ((authGMWRealNetPort n).query sq).length ≤ gluePoly cQ dQ w.length := by
  let normFn : List Bool → List Bool := fun w =>
    (maliciousGMWWordNetPort n).query ((maliciousGMWWordNetPort n).queryDecoder.decode w)
  have hnorm : ComputableInPolyTime normFn encBits encBits :=
    (maliciousGMWWordNetPort n).queryDecoder.computableInPolyTime.encoding_comp
  obtain ⟨bound, hbound, hle⟩ := hnorm.polyBounded_length
  obtain ⟨cQ, dQ, hcQ, hdQ, hcd⟩ := exists_le_gluePoly hbound
  refine ⟨cQ, dQ, hcQ, hdQ, fun w sq hdec => ?_⟩
  have h1 : (normFn w).length ≤ gluePoly cQ dQ w.length := (hle w).trans (hcd w.length)
  have h2 : normFn w = true :: (authGMWRealNetPort n).query sq := by
    simp only [normFn, hdec]
    rfl
  rw [h2, List.length_cons] at h1
  omega

private theorem repliesFitOn_liftParty_of_le {n : ℕ} [NeZero n] {α State : Type}
    {NQ NR : Type} (nq : WordPort NQ NR)
    (D : Machine OracleSpec.empty (protocolSpec n (AuthGMWInput n) AuthGMWOutput NQ NR))
    (b cap : ℕ) (hcap : 4 ≤ cap)
    (o : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) α)
    (hqs : OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) prog)
    (sD : D.State) (t : State) :
    RepliesFitOn D WordInterface.empty (WordInterface.protocol (authGMWPartyPort n) nq) b cap o
      (liftParty prog) sD t := by
  induction prog generalizing sD t with
  | pure a => exact .pure a sD t
  | liftBind op cont ih =>
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at hqs
    cases op with
    | inl k =>
      change RepliesFitOn D WordInterface.empty _ b cap o
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u => liftParty (cont u)) sD t
      exact .coin fun u => ih u (hqs.2 u) sD t
    | inr jq =>
      change RepliesFitOn D WordInterface.empty _ b cap o
        (queryParty jq.1 jq.2 >>= fun r => liftParty (cont r)) sD t
      refine .query (fun x _ => (length_authGMWPartyPort_reply_le n x.1.1).trans hcap)
        fun x _ => ih x.1.1 (hqs.2 x.1.1) x.1.2 x.2

private theorem runFrom_liftParty_state_le {n : ℕ} [NeZero n] {α : Type} {NQ NR : Type}
    {nq : WordPort NQ NR}
    {D : ℕ → Finset (Fin n) → Machine OracleSpec.empty
      (protocolSpec n (AuthGMWInput n) AuthGMWOutput NQ NR)}
    (d : PPTCertificate D WordInterface.empty (WordInterface.protocol (authGMWPartyPort n) nq))
    (cDG dDG Q_hyb : ℕ)
    (hstep : ∀ (p : PPTParam n) (jq : Fin n × AuthGMWInput n)
      (s : (D p.secParam p.corrupted).State)
      (y : Option AuthGMWOutput × (D p.secParam p.corrupted).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((D p.secParam p.corrupted).handle (.inl jq)).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s).length + gluePoly cDG dDG
          (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
            ((authGMWPartyPort n).query jq).length + 6))
    (p : PPTParam n) (prog : ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) α)
    {k : ℕ} (hk : OracleComp.IsQueryBounded prog k)
    (hqs : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => False) fun jq => ((authGMWPartyPort n).query jq).length ≤ Q_hyb) prog)
    (s : (D p.secParam p.corrupted).State)
    (v : α × (D p.secParam p.corrupted).State)
    (hv : v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      ((D p.secParam p.corrupted).runFrom (liftParty prog) s))) :
    ((d.codec p.secParam p.corrupted).enc v.2).length ≤
      ((d.codec p.secParam p.corrupted).enc s).length +
        k * gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6) := by
  induction hk generalizing s v with
  | pure a _ =>
    rw [liftParty_pure, Machine.runFrom_pure] at hv
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure
      (show v ∈ OracleComp.support (pure (a, s) :
        FunctionOracleComp WordInterface.empty.Channel _) from hv)
    exact Nat.le_add_right _ _
  | liftBind op cont m _ ih =>
    rw [queriesSatisfy_query_bind_iff] at hqs
    cases op with
    | inl j =>
      rw [show (OracleComp.query (Sum.inl j) >>= cont) =
        ProbOracleComp.sample (ProbComp.unifFin j) >>= cont from rfl] at hv
      rw [liftParty_bind, liftParty_sample, Machine.runFrom_bind, Machine.runFrom_sample,
        bind_map_left] at hv
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hv
      obtain ⟨u, _, hu⟩ := OracleComp.mem_supportWith_bind_iff.mp hv
      exact (ih u (hqs.2 u) s v hu).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) _)
    | inr jq =>
      rw [show (OracleComp.query (Sum.inr jq) >>= cont) =
        ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) jq >>= cont
        from rfl] at hv
      rw [liftParty_bind, liftParty_query, Machine.runFrom_bind, queryParty,
        Machine.runFrom_query] at hv
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hv
      obtain ⟨y, hy, hyCont⟩ := OracleComp.mem_supportWith_bind_iff.mp hv
      have h1 := (hstep p jq s y hy).trans (Nat.add_le_add_left
        (gluePoly_mono_right cDG dDG (Nat.add_le_add_right (Nat.add_le_add_left hqs.1 _) 6)) _)
      have h2 := ih y.1 (hqs.2 y.1) y.2 v hyCont
      rw [Nat.succ_mul]
      omega

private noncomputable def maliciousGMWWordCap {n : ℕ} {ιJ : Type} {J : ιJ → Type}
    {D : ℕ → Finset (Fin n) → Machine OracleSpec.empty J} {iJ : WordInterface J}
    {chE : Type} (d : PPTCertificate D WordInterface.empty iJ)
    (cD dD cQ dQ : ℕ) (x : PPTParam n × (chE × List Bool) × List Bool) : ℕ :=
  let initLen := ((d.codec x.1.secParam x.1.corrupted).enc
    ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2))).length
  max 4 (gluePoly cD dD (4 * x.1.secParam + 2 * Nat.card (Finset (Fin n)) +
    4 * Nat.card iJ.Channel + 2 * gluePoly cQ dQ x.2.1.2.length + initLen + 8))

private theorem computable_maliciousGMWWordCap {n : ℕ} {ιJ : Type} {J : ιJ → Type}
    {D : ℕ → Finset (Fin n) → Machine OracleSpec.empty J} {iJ : WordInterface J}
    {chE : Type} [Finite chE] (d : PPTCertificate D WordInterface.empty iJ) (cD dD cQ dQ : ℕ) :
    ComputableInPolyTime (maliciousGMWWordCap (chE := chE) d cD dD cQ dQ)
      (encHandlerCall (encPPTParam n) (encFinite chE) encBits) encUnary := by
  have hd := d.normalize
  have hnorm : ComputableInPolyTime
      (fun x : PPTParam n × (chE × List Bool) × List Bool =>
        (d.codec x.1.secParam x.1.corrupted).enc
          ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2)))
      (encHandlerCall (encPPTParam n) (encFinite chE) encBits) encBits := by
    unfold encHandlerCall
    realize_ppt
  have hinit := ComputableInPolyTime.length_bits.comp hnorm
  have hsec : ComputableInPolyTime
      (fun x : PPTParam n × (chE × List Bool) × List Bool => x.1.secParam)
      (encHandlerCall (encPPTParam n) (encFinite chE) encBits) encUnary := by
    unfold encHandlerCall
    realize_ppt
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (chE × List Bool) × List Bool => x.2.1.2.length)
      (encHandlerCall (encPPTParam n) (encFinite chE) encBits) encUnary := by
    have _ := ComputableInPolyTime.length_bits
    unfold encHandlerCall
    realize_ppt
  have hqpoly : ComputableInPolyTime (fun x => gluePoly cQ dQ x.2.1.2.length)
      (encHandlerCall (encPPTParam n) (encFinite chE) encBits) encUnary := by
    unfold gluePoly
    have hpow := (ComputableInPolyTime.unary_pow dQ).comp
      (ComputableInPolyTime.unary_add.comp (hreq.prod (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const cQ).prod hpow)
  have harg : ComputableInPolyTime
      (fun x : PPTParam n × (chE × List Bool) × List Bool =>
        4 * x.1.secParam + 2 * Nat.card (Finset (Fin n)) + 4 * Nat.card iJ.Channel +
          2 * gluePoly cQ dQ x.2.1.2.length +
          ((d.codec x.1.secParam x.1.corrupted).enc
            ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2))).length + 8)
      (encHandlerCall (encPPTParam n) (encFinite chE) encBits) encUnary := by
    have _ := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hsec)
    have _ := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hqpoly)
    realize_ppt
  have hglue : ComputableInPolyTime
      (fun x => gluePoly cD dD (4 * x.1.secParam + 2 * Nat.card (Finset (Fin n)) +
        4 * Nat.card iJ.Channel + 2 * gluePoly cQ dQ x.2.1.2.length +
        ((d.codec x.1.secParam x.1.corrupted).enc
          ((d.codec x.1.secParam x.1.corrupted).decode (dropDelimited x.2.2))).length + 8))
      (encHandlerCall (encPPTParam n) (encFinite chE) encBits) encUnary := by
    unfold gluePoly
    have hpow := (ComputableInPolyTime.unary_pow dD).comp
      (ComputableInPolyTime.unary_add.comp (harg.prod (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const cD).prod hpow)
  exact ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 4).prod hglue)

private noncomputable def maliciousGMWWordGrowth (n K cDG dDG cQ dQ Q_hyb : ℕ)
    (p : PPTParam n) (w : List Bool) : ℕ :=
  2 * Nat.card (Fin n → Bool) +
    max (K * gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6))
      (gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
        gluePoly cQ dQ w.length + 6))

private theorem polyBounded_maliciousGMWWordGrowth (n K cDG dDG cQ dQ Q_hyb : ℕ) :
    PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => maliciousGMWWordGrowth n K cDG dDG cQ dQ Q_hyb x.1 x.2) := by
  let P : Polynomial ℕ :=
    Polynomial.C (2 * Nat.card (Fin n → Bool)) + Polynomial.C (max K 1) * (Polynomial.C cDG *
      (Polynomial.C 4 * Polynomial.X + Polynomial.C (2 * Nat.card (Finset (Fin n)) + Q_hyb + 7) +
        Polynomial.C cQ * (Polynomial.X + 1) ^ dQ) ^ dDG)
  refine ⟨fun m => P.eval m, PolynomiallyBounded.polynomial_eval P, fun ⟨p, w⟩ => ?_⟩
  set N := (encProd (encPPTParam n) encBits (p, w)).length
  have hp : p.secParam ≤ N := by
    have hp0 : p.secParam ≤ (encPPTParam n p).length := by
      enc_len [encPPTParam_apply, encPPTParamFields]
    have hp1 : (encPPTParam n p).length ≤ N := by
      simp only [N, length_encProd]
      omega
    exact hp0.trans hp1
  have hw : w.length ≤ N := by
    simp only [N, length_encProd, encBits_apply]
    omega
  have h1 : Q_hyb ≤ Q_hyb + cQ * (N + 1) ^ dQ := Nat.le_add_right _ _
  have h2 : gluePoly cQ dQ w.length ≤ Q_hyb + cQ * (N + 1) ^ dQ := by
    unfold gluePoly
    exact (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) dQ)).trans
      (Nat.le_add_left _ _)
  have hstep (u : ℕ) (hu : u ≤ Q_hyb + cQ * (N + 1) ^ dQ) :
      gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + u + 6) ≤
        cDG * (4 * N + (2 * Nat.card (Finset (Fin n)) + Q_hyb + 7) + cQ * (N + 1) ^ dQ) ^ dDG :=
    Nat.mul_le_mul_left cDG (Nat.pow_le_pow_left (by omega) dDG)
  have hL : K * gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6) ≤
      max K 1 * (cDG * (4 * N + (2 * Nat.card (Finset (Fin n)) + Q_hyb + 7) +
        cQ * (N + 1) ^ dQ) ^ dDG) :=
    Nat.mul_le_mul (le_max_left _ _) (hstep Q_hyb h1)
  have hR : gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
        gluePoly cQ dQ w.length + 6) ≤
      max K 1 * (cDG * (4 * N + (2 * Nat.card (Finset (Fin n)) + Q_hyb + 7) +
        cQ * (N + 1) ^ dQ) ^ dDG) := by
    simpa [one_mul] using Nat.mul_le_mul (le_max_right K 1) (hstep _ h2)
  have hmax := Nat.add_le_add_left (max_le hL hR) (2 * Nat.card (Fin n → Bool))
  simpa [maliciousGMWWordGrowth, P, N, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat] using hmax

private theorem fits_maliciousGMWWord_net (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {D : ℕ → Finset (Fin n) →
      Machine OracleSpec.empty (protocolSpec n (AuthGMWInput n) AuthGMWOutput
        (AuthGMWRealQ n) (AuthGMWRealR n))}
    (d : PPTCertificate D WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)))
    {cD dD cQ dQ : ℕ}
    (hD : ∀ (p : PPTParam n) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)).reply q y.1).length ≤
        gluePoly cD dD (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
          4 * Nat.card (WordInterface.protocol (authGMWPartyPort n)
            (authGMWRealNetPort n)).Channel +
          2 * ((WordInterface.protocol
            (authGMWPartyPort n) (authGMWRealNetPort n)).request q).length +
          ((d.codec p.secParam p.corrupted).enc s).length + 8))
    (hsubQ : ∀ w sq, (maliciousGMWWordNetPort n).queryDecoder.decode w = .inr sq →
      ((authGMWRealNetPort n).query sq).length ≤ gluePoly cQ dQ w.length)
    {σ : Type} (p : PPTParam n)
    (chNet : (WordInterface.net (maliciousGMWWordNetPort n)).Channel) (w stW : List Bool)
    (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (s1 : (UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
      (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).State)
    (s2 : (D p.secParam p.corrupted).State) (t : σ)
    (hs2 : s2 = (d.codec p.secParam p.corrupted).decode (dropDelimited stW)) :
    let iE := WordInterface.protocol (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n)
    let iJ := WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)
    RepliesFitOn (D p.secParam p.corrupted) WordInterface.empty iJ p.replyBound
      (maliciousGMWWordCap d cD dD cQ dQ
        (p, ((Sum.inr chNet : iE.Channel), w), stW)) o
      (((UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
        (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).handle
        (iE.decodeQuery (.inr chNet) w)).run s1)
      s2 t := by
  intro iE iJ
  cases hdec : (maliciousGMWWordNetPort n).queryDecoder.decode w with
  | inl u =>
    cases u
    have hq : iE.decodeQuery (.inr chNet) w = .inr (.inl ()) := by
      dsimp only [iE, WordInterface.decodeQuery, WordInterface.protocol, WordInterface.sum,
        WordInterface.net]
      rw [hdec]
    rw [hq]
    dsimp only [UC.hybridWrap, UC.hybridWrapWith, maliciousGMWAuthHybrid]
    let s1' : Fin n → Bool := s1
    change RepliesFitOn (D p.secParam p.corrupted) WordInterface.empty iJ p.replyBound _ o
      (liftParty ((Sum.inl <$> maliciousGMWAuthHybridHandle n wIn wOut C (.inr ())).run s1'))
      s2 t
    rw [StateT.run_map]
    dsimp only [StateT.run]
    exact repliesFitOn_liftParty_of_le (authGMWRealNetPort n) _ p.replyBound _
      (le_max_left _ _) o _ ((OracleComp.queriesSatisfy_map_iff _ _).mpr
        (queriesSatisfy_maliciousGMWAuthHybridHandle n wIn wOut C (.inr ()) s1')) s2 t
  | inr sq =>
    have hq : iE.decodeQuery (.inr chNet) w = .inr (.inr sq) := by
      dsimp only [iE, WordInterface.decodeQuery, WordInterface.protocol, WordInterface.sum,
        WordInterface.net]
      rw [hdec]
    have hrun : ((UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
        (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).handle
        (.inr (.inr sq))).run s1 =
        ProbOracleComp.query (spec := protocolSpec n (AuthGMWInput n) AuthGMWOutput
          (AuthGMWRealQ n) (AuthGMWRealR n)) (.inr sq) >>=
          fun r => pure (Sum.inr r, s1) := by
      dsimp only [UC.hybridWrap, UC.hybridWrapWith, StateT.lift, UC.queryAdv, StateT.run]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    rw [hq, hrun]
    refine .query (fun z hz => ?_) (fun z _ => .pure _ z.1.2 z.2)
    have hlen := hD p (.inr sq) s2 z.1 (ProbOracleComp.mem_support_of_mem o hz)
    have hreq := hsubQ w sq hdec
    have hinit : ((d.codec p.secParam p.corrupted).enc s2).length =
        ((d.codec p.secParam p.corrupted).enc
          ((d.codec p.secParam p.corrupted).decode (dropDelimited stW))).length :=
      congrArg (fun u => ((d.codec p.secParam p.corrupted).enc u).length) hs2
    refine hlen.trans ?_
    dsimp only [maliciousGMWWordCap]
    refine (gluePoly_mono_right cD dD ?_).trans (le_max_right _ _)
    dsimp only [iJ, WordInterface.request, WordInterface.protocol, WordInterface.sum,
      WordInterface.net]
    rw [Sum.elim_inr]
    omega

private theorem fits_maliciousGMWWord (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {D : ℕ → Finset (Fin n) →
      Machine OracleSpec.empty (protocolSpec n (AuthGMWInput n) AuthGMWOutput
        (AuthGMWRealQ n) (AuthGMWRealR n))}
    (d : PPTCertificate D WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)))
    {cD dD cQ dQ : ℕ}
    (hD : ∀ (p : PPTParam n) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)).reply q y.1).length ≤
        gluePoly cD dD (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
          4 * Nat.card (WordInterface.protocol (authGMWPartyPort n)
            (authGMWRealNetPort n)).Channel +
          2 * ((WordInterface.protocol
            (authGMWPartyPort n) (authGMWRealNetPort n)).request q).length +
          ((d.codec p.secParam p.corrupted).enc s).length + 8))
    (hsubQ : ∀ w sq, (maliciousGMWWordNetPort n).queryDecoder.decode w = .inr sq →
      ((authGMWRealNetPort n).query sq).length ≤ gluePoly cQ dQ w.length) :
    let a := (maliciousGMWAuthHybridCertLocal n wIn wOut C).hybridWrap
      (nq := authGMWRealNetPort n)
    let iE := WordInterface.protocol (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n)
    let iJ := WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)
    ∀ (x : PPTParam n × (iE.Channel × List Bool) × List Bool) (σ : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)) (t : σ),
      let (p, (ch, w), stW) := x
      let s := (a.codec.comp d.codec p.secParam p.corrupted).decode stW
      let q := iE.decodeQuery ch w
      RepliesFitOn (D p.secParam p.corrupted) WordInterface.empty iJ p.replyBound
        (maliciousGMWWordCap d cD dD cQ dQ x) o
        (((UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
          (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).handle q).run s.1)
        s.2 t := by
  rintro a iE iJ ⟨p, ⟨ch, w⟩, stW⟩ σ o t
  let s := (a.codec.comp d.codec p.secParam p.corrupted).decode stW
  rcases ch with ⟨⟩ | chNet
  · change RepliesFitOn (D p.secParam p.corrupted) WordInterface.empty iJ p.replyBound _ o
      (liftParty ((maliciousGMWAuthHybridHandle n wIn wOut C _).run s.1)) s.2 t
    exact repliesFitOn_liftParty_of_le (authGMWRealNetPort n) _ p.replyBound _
      (le_max_left _ _) o _ (queriesSatisfy_maliciousGMWAuthHybridHandle n wIn wOut C _ s.1)
      s.2 t
  · exact fits_maliciousGMWWord_net n wIn wOut C d hD hsubQ p chNet w stW o s.1 s.2 t rfl

private theorem preserve_maliciousGMWWord_net (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (D : ℕ → Finset (Fin n) →
      Machine OracleSpec.empty (protocolSpec n (AuthGMWInput n) AuthGMWOutput
        (AuthGMWRealQ n) (AuthGMWRealR n)))
    (d : PPTCertificate D WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)))
    {cDG dDG cQ dQ Q_hyb : ℕ}
    (hD : ∀ (p : PPTParam n) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s).length + gluePoly cDG dDG
          (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
            ((WordInterface.protocol
              (authGMWPartyPort n) (authGMWRealNetPort n)).request q).length + 6))
    (hQ_hyb : ∀ q st, OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => False) fun jq => ((authGMWPartyPort n).query jq).length ≤ Q_hyb)
      ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st))
    (hsubQ : ∀ w sq, (maliciousGMWWordNetPort n).queryDecoder.decode w = .inr sq →
      ((authGMWRealNetPort n).query sq).length ≤ gluePoly cQ dQ w.length)
    (p : PPTParam n)
    (chNet : (WordInterface.net (maliciousGMWWordNetPort n)).Channel) (wq : List Bool)
    (s : (UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
      (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).State ×
      (D p.secParam p.corrupted).State)
    (v : (protocolSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n)
        ((WordInterface.protocol (sfePartyPort n wIn wOut)
          (maliciousGMWWordNetPort n)).decodeQuery (.inr chNet) wq) ×
        (UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
          (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).State) ×
        (D p.secParam p.corrupted).State) :
    let iE := WordInterface.protocol (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n)
    v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      ((D p.secParam p.corrupted).runFrom
        (((UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
          (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).handle
          (iE.decodeQuery (.inr chNet) wq)).run s.1) s.2)) →
    ((d.codec p.secParam p.corrupted).enc v.2).length ≤
      ((d.codec p.secParam p.corrupted).enc s.2).length +
        max (gmwHybridBudget n wIn wOut C *
            gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6))
          (gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
            gluePoly cQ dQ wq.length + 6)) := by
  intro iE hv
  cases hdec : (maliciousGMWWordNetPort n).queryDecoder.decode wq with
  | inl u =>
    cases u
    have hq : iE.decodeQuery (.inr chNet) wq = .inr (.inl ()) := by
      dsimp only [iE, WordInterface.decodeQuery, WordInterface.protocol, WordInterface.sum,
        WordInterface.net]
      rw [hdec]
    revert v hv
    rw [hq]
    intro v hv
    dsimp only [UC.hybridWrap, UC.hybridWrapWith, maliciousGMWAuthHybrid] at hv
    let s1' : Fin n → Bool := s.1
    change v ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      ((D p.secParam p.corrupted).runFrom (liftParty ((Sum.inl <$>
        maliciousGMWAuthHybridHandle n wIn wOut C (.inr ())).run s1')) s.2)) at hv
    rw [StateT.run_map] at hv
    dsimp only [StateT.run] at hv
    have hrun := runFrom_liftParty_state_le d cDG dDG Q_hyb (fun p' jq => hD p' (.inl jq)) p
      ((fun x => (Sum.inl x.1, x.2)) <$>
        (maliciousGMWAuthHybridHandle n wIn wOut C (.inr ())).run s1')
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_maliciousGMWAuthHybridHandle n wIn wOut C (.inr ()) s1'))
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (hQ_hyb (.inr ()) s1')) s.2 v hv
    exact hrun.trans (Nat.add_le_add_left (le_max_left _ _) _)
  | inr sq =>
    have hq : iE.decodeQuery (.inr chNet) wq = .inr (.inr sq) := by
      dsimp only [iE, WordInterface.decodeQuery, WordInterface.protocol, WordInterface.sum,
        WordInterface.net]
      rw [hdec]
    revert v hv
    rw [hq]
    intro v hv
    have hrun : ((UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
        (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).handle
        (.inr (.inr sq))).run s.1 =
        (fun r => (Sum.inr r, s.1)) <$>
          ProbOracleComp.query (spec := protocolSpec n (AuthGMWInput n) AuthGMWOutput
            (AuthGMWRealQ n) (AuthGMWRealR n)) (.inr sq) := by
      dsimp only [UC.hybridWrap, UC.hybridWrapWith, StateT.lift, UC.queryAdv, StateT.run]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    rw [hrun, Machine.runFrom_map, Machine.runFrom_query] at hv
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hv
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
    refine (hD p (.inr sq) s.2 y hy).trans (Nat.add_le_add_left
      ((gluePoly_mono_right cDG dDG ?_).trans (le_max_right _ _)) _)
    dsimp only [WordInterface.request, WordInterface.protocol, WordInterface.sum, WordInterface.net]
    rw [Sum.elim_inr]
    have hreq := hsubQ wq sq hdec
    omega

private theorem preserve_maliciousGMWWord (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (D : ℕ → Finset (Fin n) →
      Machine OracleSpec.empty (protocolSpec n (AuthGMWInput n) AuthGMWOutput
        (AuthGMWRealQ n) (AuthGMWRealR n)))
    (d : PPTCertificate D WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWRealNetPort n)))
    {cDG dDG cQ dQ Q_hyb : ℕ}
    (hD : ∀ (p : PPTParam n) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((D p.secParam p.corrupted).handle q).run s)) →
      ((d.codec p.secParam p.corrupted).enc y.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s).length + gluePoly cDG dDG
          (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
            ((WordInterface.protocol
              (authGMWPartyPort n) (authGMWRealNetPort n)).request q).length + 6))
    (hQ_hyb : ∀ q st, OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => False) fun jq => ((authGMWPartyPort n).query jq).length ≤ Q_hyb)
      ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st))
    (hsubQ : ∀ w sq, (maliciousGMWWordNetPort n).queryDecoder.decode w = .inr sq →
      ((authGMWRealNetPort n).query sq).length ≤ gluePoly cQ dQ w.length) :
    let a := (maliciousGMWAuthHybridCertLocal n wIn wOut C).hybridWrap
      (nq := authGMWRealNetPort n)
    let iE := WordInterface.protocol (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n)
    let codec := a.codec.comp d.codec
    ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (Fin n → Bool) × (D p.secParam p.corrupted).State),
      let w := (codec p.secParam p.corrupted).enc s
      ∀ r ∈ OracleComp.support (wordHandle (fun κ Cset =>
          (UC.hybridWrap (maliciousGMWAuthHybrid n wIn wOut C κ Cset)).comp (D κ Cset))
          WordInterface.empty iE codec p req w),
        r.2.length ≤ w.length +
          maliciousGMWWordGrowth n (gmwHybridBudget n wIn wOut C) cDG dDG cQ dQ Q_hyb p req.2 := by
  intro a iE codec p req s w r hr
  let s' : ((UC.hybridWrap (NQ := AuthGMWRealQ n) (NR := AuthGMWRealR n)
      (maliciousGMWAuthHybrid n wIn wOut C p.secParam p.corrupted)).comp
      (D p.secParam p.corrupted)).State := s
  dsimp only [wordHandle] at hr
  rw [(a.codec.comp d.codec p.secParam p.corrupted).decode_enc s'] at hr
  simp only [Machine.comp, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map, Functor.map_map] at hr
  obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  have hD_step : ((d.codec p.secParam p.corrupted).enc v.2).length ≤
      ((d.codec p.secParam p.corrupted).enc s.2).length +
        max (gmwHybridBudget n wIn wOut C *
            gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) + Q_hyb + 6))
          (gluePoly cDG dDG (4 * p.secParam + 2 * Nat.card (Finset (Fin n)) +
            gluePoly cQ dQ req.2.length + 6)) := by
    rcases req with ⟨⟨⟩ | chNet, wq⟩
    · have hrun := runFrom_liftParty_state_le d cDG dDG Q_hyb (fun p' jq => hD p' (.inl jq)) p
        ((maliciousGMWAuthHybridHandle n wIn wOut C
          (.inl ((sfePartyPort n wIn wOut).queryDecoder.decode wq))).run s.1)
        (isQueryBounded_maliciousGMWAuthHybridHandle n wIn wOut C
          (.inl ((sfePartyPort n wIn wOut).queryDecoder.decode wq)) s.1)
        (hQ_hyb _ s.1) s.2 v hv
      exact hrun.trans (Nat.add_le_add_left (le_max_left _ _) _)
    · exact preserve_maliciousGMWWord_net n wIn wOut C D d hD hQ_hyb hsubQ p chNet wq s v hv
  have ha_len : ((a.codec p.secParam p.corrupted).enc v.1.2).length ≤ Nat.card (Fin n → Bool) :=
    (length_encFinite_lt (α := Fin n → Bool) v.1.2).le
  change (encProd ((a.codec p.secParam p.corrupted).enc)
      ((d.codec p.secParam p.corrupted).enc) (v.1.2, v.2)).length ≤
    (encProd ((a.codec p.secParam p.corrupted).enc)
      ((d.codec p.secParam p.corrupted).enc) (s.1, s.2)).length +
      maliciousGMWWordGrowth n (gmwHybridBudget n wIn wOut C) cDG dDG cQ dQ Q_hyb p req.2
  rw [length_encProd, length_encProd]
  dsimp only [maliciousGMWWordGrowth]
  omega

/-- Strict-PPT (`Protocol.IsPPT`) certificate for `maliciousGMWWordProtocol n wIn wOut C` over
`(sfePartyPort n wIn wOut, maliciousGMWWordNetPort n)` at every fixed `n ≥ 1` (`[NeZero n]`) and
fixed Boolean circuit `C`.

Inherits the synchronous-barrier, circuit-`C`-dependent branching, implicit-relay, and
shared-transcript stand-ins of `authGMWHybridWord`, together with the non-circuit-uniform
`Decoder.finite` / `ComputableInPolyTime.of_finite` witnesses of
`maliciousGMWAuthHybrid_handle_isOraclePPT` (scaling with `2 ^ n`). Not ITM UC [Canetti2020]. -/
theorem maliciousGMWWordProtocol_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocol n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n) := by
  obtain ⟨d₀⟩ := authGMWWordProtocol_isPPT n (cap := gmwCap n wIn wOut C)
    (ComputableInPolyTime.const (gmwCapVal n wIn wOut C))
  let d := d₀.routeCorrupt (WordPort.computable_partyIndex (authGMWInputPort n))
  let a := (maliciousGMWAuthHybridCertLocal n wIn wOut C).hybridWrap
    (nq := authGMWRealNetPort n)
  obtain ⟨cD, dD, cDG, dDG, hcD, hdD, hcDG, hdDG, hD⟩ := empty_handle_bounds d
  obtain ⟨Q_hyb, hQ_hyb⟩ := exists_maliciousGMWAuthHybrid_queryLen_le n wIn wOut C
  obtain ⟨cQ, dQ, hcQ, hdQ, hsubQ⟩ := exists_subNet_reqLen_poly n
  exact ⟨PPTCertificate.compOfReachable a d
    (maliciousGMWWordCap d cD dD cQ dQ)
    (computable_maliciousGMWWordCap d cD dD cQ dQ)
    (fits_maliciousGMWWord n wIn wOut C d (fun p q s y hy => (hD p q s y hy).1) hsubQ)
    (maliciousGMWWordGrowth n (gmwHybridBudget n wIn wOut C) cDG dDG cQ dQ Q_hyb)
    (polyBounded_maliciousGMWWordGrowth n (gmwHybridBudget n wIn wOut C) cDG dDG cQ dQ Q_hyb)
    (preserve_maliciousGMWWord n wIn wOut C _ d (fun p q s y hy => (hD p q s y hy).2) hQ_hyb
      hsubQ)⟩

end StrictPPT

/-! ### Execution equivalence, polynomial call bounds, and realization transfer -/

section ExecutionAndRealization

/-- Exact UC execution equivalence between `maliciousGMWWordProtocol n wIn wOut C` and
`maliciousGMWProtocolOfHComMul n wIn wOut C` for all adversaries, corruption sets, environments,
security parameters, and auxiliary inputs (`#1212`).

In this fixed-circuit, static-corruption, pull-based UC model, `maliciousGMWWordProtocol` and
`maliciousGMWProtocolOfHComMul` induce identical execution distributions by lifting
`eval_exec_authGMWWordProtocol_eq` through `exec_compose_dummy`. -/
theorem eval_exec_maliciousGMWWordProtocol_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) A Cset Z κ z).eval := by
  calc (exec (maliciousGMWWordProtocol n wIn wOut C) A Cset Z κ z).eval
      = (exec (maliciousGMWWordProtocol n wIn wOut C) (dummyAdversary n _ _) Cset
          (absorbAdversary Cset A Z) κ z).eval := by rw [exec_eq_exec_dummy]
    _ = (exec (authGMWWordProtocol n (gmwCap n wIn wOut C)) (dummyAdversary n _ _) Cset
          (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C)
            (absorbAdversary Cset A Z)) κ z).eval := by
          rw [maliciousGMWWordProtocol, exec_compose_dummy]
    _ = (exec (authGMWProtocol n (gmwCap n wIn wOut C)) (dummyAdversary n _ _) Cset
          (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C)
            (absorbAdversary Cset A Z)) κ z).eval :=
          eval_exec_authGMWWordProtocol_eq n (gmwCap n wIn wOut C) _ Cset _ κ z
    _ = (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) (dummyAdversary n _ _) Cset
          (absorbAdversary Cset A Z) κ z).eval := by
          rw [maliciousGMWProtocolOfHComMul, exec_compose_dummy]
    _ = (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) A Cset Z κ z).eval := by
          rw [← exec_eq_exec_dummy]

/-- `authGMWHybridWord n cap` matches `authGMWHybrid`'s constant per-activation oracle call
budget `authGMWHybridBudget n` via `AuthGMWWordState.map_netHandleWord`. -/
theorem authGMWHybridWord_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWHybridWord n cap).PolyBounded (Polynomial.C (authGMWHybridBudget n)) := fun κ Cset => by
  rw [Polynomial.eval_C]
  refine ⟨.pure _ _, fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · dsimp only [authGMWHybridWord, StateT.run]
    split_ifs <;> exact .pure _ _
  · have hq := (authGMWHybrid_polyBounded n cap κ Cset).2 (.inr q) (st.toHybridState (cap κ))
    rw [Polynomial.eval_C] at hq
    refine (OracleComp.isCostBounded_map_iff
      (Prod.map id (AuthGMWWordState.HybridState.toHybridState (cap κ))) _ _).mp ?_
    change OracleComp.IsQueryBounded
      (Prod.map id (AuthGMWWordState.HybridState.toHybridState (cap κ)) <$>
        AuthGMWWordState.netHandleWord κ (cap κ) Cset q st) (authGMWHybridBudget n)
    rw [AuthGMWWordState.map_netHandleWord κ (cap κ) Cset q st]
    exact hq

/-- Deterministic word-state commitment functionality `fMultiHComWord n cap` makes `0` oracle
queries per activation. -/
theorem fMultiHComWord_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (fMultiHComWord n cap).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨.pure _ _, fun q _ => ?_⟩
  rcases q with ⟨i, x⟩ | bq <;> exact .pure _ _

/-- Call-bounded polynomial budget for `maliciousGMWWordProtocol n wIn wOut C` conditioned on a
call budget `pMul` for `fHComMulWord` (which lacks `@[expose]` outside `HComMulWordState`). -/
theorem maliciousGMWWordProtocol_polyBounded_of_fHComMulWord (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {pMul : Polynomial ℕ}
    (hMul : (fHComMulWord (authGMWPairCap (gmwCap n wIn wOut C))).toProtocol.PolyBounded pMul) :
    (maliciousGMWWordProtocol n wIn wOut C).PolyBounded
      (maliciousGMWWordProtocolPoly n wIn wOut C pMul) := by
  have hsubFam : ∀ j : Fin (pairCount n + 1),
      (authGMWSubFamilyWord n (gmwCap n wIn wOut C) j).PolyBounded pMul := fun j => by
    refine Fin.cases ?_ (fun e => ?_) j
    · exact (fMultiHComWord_polyBounded n _).mono fun κ => by
        rw [Polynomial.eval_zero]
        exact Nat.zero_le _
    · exact hMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  have hauth : (authGMWWordProtocol n (gmwCap n wIn wOut C)).PolyBounded
      ((Polynomial.C (authGMWHybridBudget n) + 1) * (Polynomial.C (pairCount n + 1) * pMul + 1) +
        Polynomial.C (pairCount n + 1) * pMul) :=
    composeHetFamily_polyBounded (authGMWHybridWord_polyBounded n (gmwCap n wIn wOut C)) hsubFam
  exact compose_polyBounded (maliciousGMWAuthHybrid_polyBounded n wIn wOut C) hauth

/-- Zero-error statistical UC emulation of `maliciousGMWProtocolOfHComMul n wIn wOut C` by
`maliciousGMWWordProtocol n wIn wOut C` (`#1212`; call-bounded `Emulates` in this library's
fixed-circuit, static-corruption, pull-based model, not `EmulatesOn` or [Canetti2020]). -/
theorem emulates_maliciousGMWWordProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Emulates (maliciousGMWWordProtocol n wIn wOut C)
      (maliciousGMWProtocolOfHComMul n wIn wOut C) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, fun _ => ⟨0, negligible_zero, fun Cset Z _ κ z => ?_⟩⟩
  simp only [advantage, Game.advantage, eval_exec_maliciousGMWWordProtocol_eq, nnDist_self]
  exact le_rfl

/-- Reverse zero-error statistical UC emulation: `maliciousGMWProtocolOfHComMul n wIn wOut C`
emulates `maliciousGMWWordProtocol n wIn wOut C` (`#1212`; call-bounded `Emulates`, not
`EmulatesOn` or [Canetti2020]). -/
theorem emulates_maliciousGMWProtocolOfHComMul_of_word (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Emulates (maliciousGMWProtocolOfHComMul n wIn wOut C)
      (maliciousGMWWordProtocol n wIn wOut C) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, fun _ => ⟨0, negligible_zero, fun Cset Z _ κ z => ?_⟩⟩
  simp only [advantage, Game.advantage, eval_exec_maliciousGMWWordProtocol_eq, nnDist_self]
  exact le_rfl

/-- In the synchronous-barrier `authGMWHybrid` model, `maliciousGMWWordProtocol n wIn wOut C`
statistically UC-realizes `fsfe (MPC.circuitFunctionality n wIn wOut C)` (`Realizes`, i.e.,
call-bounded `Emulates` rather than computational strict-PPT `EmulatesOn` or [Canetti2020]; inherits
the synchronous-barrier, circuit-`C`-branching, implicit-relay, and shared-transcript stand-ins
from `authGMWHybrid` / `authGMWHybridWord`, `#1212`, `#5285`). -/
theorem realizes_maliciousGMWWord_of_syncBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) :=
  (emulates_maliciousGMWWordProtocol n wIn wOut C).trans
    (realizes_maliciousGMW_of_hComMul_syncBarrier n wIn wOut C)

end ExecutionAndRealization

/-! ### Checked boundary and instantiation witnesses -/

section Witnesses

/-- Non-vacuity `n = 1` boundary witness for `maliciousGMWWordProtocol_isPPT` (`pairCount 1 = 0`,
only `fMultiHComWord 1` in the subroutine family). -/
private example (C : Circuit Boolean.signature (1 * 1) (1 * 1)) :
    (maliciousGMWWordProtocol 1 1 1 C).IsPPT (sfePartyPort 1 1 1) (maliciousGMWWordNetPort 1) :=
  maliciousGMWWordProtocol_isPPT 1 1 1 C

/-- Non-vacuity `n = 2` joint witness bundling strict PPT (`IsPPT`), unconditional component call
budgets for `authGMWHybridWord` and `fMultiHComWord`, and synchronous-barrier `Realizes`. -/
private example (C : Circuit Boolean.signature (2 * 1) (2 * 1)) :
    (maliciousGMWWordProtocol 2 1 1 C).IsPPT (sfePartyPort 2 1 1) (maliciousGMWWordNetPort 2) ∧
    (authGMWHybridWord 2 (gmwCap 2 1 1 C)).PolyBounded (Polynomial.C (authGMWHybridBudget 2)) ∧
    (fMultiHComWord 2 (authGMWMultiCap 2 (gmwCap 2 1 1 C))).toProtocol.PolyBounded 0 ∧
    Realizes (maliciousGMWWordProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)) :=
  ⟨maliciousGMWWordProtocol_isPPT 2 1 1 C,
    authGMWHybridWord_polyBounded 2 (gmwCap 2 1 1 C),
    fMultiHComWord_polyBounded 2 (authGMWMultiCap 2 (gmwCap 2 1 1 C)),
    realizes_maliciousGMWWord_of_syncBarrier 2 1 1 C⟩

/-- Non-vacuity `n = 3` execution-equivalence and simulator-extraction witness against
`dummyAdversary` on a `3`-party Boolean circuit. -/
private example (C : Circuit Boolean.signature (3 * 1) (3 * 1)) :
    (∀ (Cset : Finset (Fin 3))
        (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _)
        (κ : ℕ) (z : List Bool),
      (exec (maliciousGMWWordProtocol 3 1 1 C) (dummyAdversary 3 _ _) Cset Z κ z).eval =
        (exec (maliciousGMWProtocolOfHComMul 3 1 1 C) (dummyAdversary 3 _ _) Cset Z κ z).eval) ∧
    (∃ S pS, Adversary.PolyBounded S pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν, Negligible ν ∧
        ∀ (Cset : Finset (Fin 3))
          (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _),
          Z.PolyBounded pZ → ∀ κ z,
            advantage (maliciousGMWWordProtocol 3 1 1 C)
              (fsfe (MPC.circuitFunctionality 3 1 1 C)).toProtocol
              (dummyAdversary 3 _ _) S Cset Z κ z ≤ ν κ) :=
  ⟨fun Cset Z κ z => eval_exec_maliciousGMWWordProtocol_eq 3 1 1 C _ Cset Z κ z,
    realizes_maliciousGMWWord_of_syncBarrier 3 1 1 C _ _ (dummyAdversary 3 _ _) 1
      (dummyAdversary_polyBounded 3 _ _)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC

end
