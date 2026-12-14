/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.SimStep
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition

/-!
# Strict-PPT Certificates for `fAuthGMW`-Hybrid Malicious GMW, `fsfe`, and Simulator

Certifies uniform strict-PPT word execution (`IdealFunctionality.IsPPT`, `HybridProtocol.IsPPT`,
`Protocol.IsPPT`, `Adversary.IsPPT`, and `Machine.IsReplyBounded`) for:
* the ideal SFE functionality `fsfe (MPC.circuitFunctionality n wIn wOut C)` over
  `sfePartyPort n wIn wOut` and `sfeBackPort n`;
* the bounded-capacity authenticated wire functionality `fAuthGMWBounded n M` over
  `authGMWPartyPort n` and `authGMWBackPort n`;
* the hybrid protocol `maliciousGMWAuthHybrid n wIn wOut C` and the bounded composed protocol
  `maliciousGMWAuthBoundedProtocol n wIn wOut C`;
* the straight-line simulator `maliciousGMWAuthSim n wIn wOut C` and its unrestricted
  `compSim` composition `compSim (maliciousGMWAuthSim n wIn wOut C) A` for every uniform
  strict-PPT real adversary `A`.

## Model boundary

Every certificate targets this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). Because
`fAuthGMW` carries unbounded `ℕ`-indexed tables (`AuthGMWState`), honest-protocol `Protocol.IsPPT`
is certified for the capacity-matched finite-state equivalent `maliciousGMWAuthBoundedProtocol`
(whose `UC.exec` distribution equals `maliciousGMWAuthProtocol` identically, proved in
`MaliciousGMW.Realize`). No equivalence with interactive Turing machine UC ([Canetti2020]) is
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwAuthComposeNetPort`: unrouted network word port for
  `maliciousGMWAuthProtocol` (`WordPort.sum gmwAuthUnitPort (authGMWNetPort n)`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol`: `compose (maliciousGMWAuthHybrid
  n wIn wOut C) (fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.fsfe_circuitFunctionality_isPPT`,
  `Cslib.Crypto.Protocols.UC.fsfe_circuitFunctionality_toProtocol_isPPT`: strict-PPT certificates
  for `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.fAuthGMWBounded_isPPT`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWBounded_toProtocol_isPPT`: strict-PPT certificates for
  `fAuthGMWBounded n M`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_isPPT`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol_isPPT`: strict-PPT certificates for
  the hybrid and composed GMW protocols.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWAuthSim`: strict-PPT simulator certificate
  and unrestricted `compSim` closure.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Turing.MultiTapeTM Cslib.Probability

/-- Unrouted network word port of `maliciousGMWAuthProtocol` (hybrid `Unit` channel plus routed
`fAuthGMW` network port). -/
abbrev gmwAuthComposeNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  WordPort.sum gmwAuthUnitPort (authGMWNetPort n)

/-! ### Constant bit-length bounds for `encFinite` codecs -/

private noncomputable def maxEncFiniteLen (S : Type) [Finite S] : ℕ :=
  (Fintype.ofFinite S).elems.sup fun s : S => (encFinite S s).length

private theorem length_encFinite_le {S : Type} [Finite S] (s : S) :
    (encFinite S s).length ≤ maxEncFiniteLen S :=
  Finset.le_sup (f := fun s : S => (encFinite S s).length) ((Fintype.ofFinite S).complete s)

private theorem finite_sfeState (n wIn : ℕ) : Finite (SFEState n (BitString wIn)) :=
  Finite.of_equiv ((Fin n → Option (BitString wIn)) × (Fin n → Bool) × Bool)
    { toFun := fun (ins, del, ab) => ⟨ins, del, ab⟩
      invFun := fun st => (st.inputs, st.delivered, st.aborted)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-! ### Strict-PPT certificates for `fsfe (MPC.circuitFunctionality n wIn wOut C)` -/

private theorem fsfe_onInput_isPPT (n wIn wOut : ℕ) [NeZero n]
    [Finite (SFEState n (BitString wIn))] [Nonempty (SFEState n (BitString wIn))]
    [Finite (SFEInput (BitString wIn))]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (sfePartyPort n wIn wOut)
        (finiteWordCodec (SFEState n (BitString wIn)))
        (fun q => (fsfe (MPC.circuitFunctionality n wIn wOut C)).onInput q.1 q.2)) := by
  let codec := finiteWordCodec (SFEState n (BitString wIn))
  let decFn : List Bool × List Bool →
      (Fin n × SFEInput (BitString wIn)) × SFEState n (BitString wIn) :=
    fun p => ((sfePartyPort n wIn wOut).queryDecoder.decode p.1, codec.decode p.2)
  let stepFn : (Fin n × SFEInput (BitString wIn)) × SFEState n (BitString wIn) →
      List Bool × List Bool :=
    fun qs =>
      let r := SFEState.input (MPC.circuitFunctionality n wIn wOut C) qs.1.1 qs.1.2 qs.2
      ((sfePartyPort n wIn wOut).reply r.1, codec.enc r.2)
  have hdec : ComputableInPolyTime decFn (encProd encBits encBits)
      (encProd (sfePartyPort n wIn wOut).query codec.enc) := by
    rw [finiteWordCodec_enc]
    exact ((sfePartyPort n wIn wOut).queryDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.fst encBits encBits)).prod
      ((computable_finiteWordCodec_decode _).comp (ComputableInPolyTime.snd encBits encBits))
  have hstep : ComputableInPolyTime stepFn
      (encProd (sfePartyPort n wIn wOut).query codec.enc) (encProd encBits encBits) :=
    ComputableInPolyTime.of_finite stepFn
  exact (hstep.comp hdec).isPPTOn.congr fun x => by
    simp only [IdealFunctionality.wordStep, StateT.run, decFn, stepFn]
    rfl

private theorem fsfe_onBackdoor_isPPT (n wIn : ℕ) [NeZero n]
    [Finite (SFEState n (BitString wIn))] [Nonempty (SFEState n (BitString wIn))]
    [Finite (SFEBackdoor n)] :
    IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
      (IdealFunctionality.wordStep (sfeBackPort n)
        (finiteWordCodec (SFEState n (BitString wIn)))
        (fun q s => pure (SFEState.backdoor q s))) := by
  let codec := finiteWordCodec (SFEState n (BitString wIn))
  let decFn : List Bool × List Bool → SFEBackdoor n × SFEState n (BitString wIn) :=
    fun p => ((sfeBackPort n).queryDecoder.decode p.1, codec.decode p.2)
  let stepFn : SFEBackdoor n × SFEState n (BitString wIn) → List Bool × List Bool :=
    fun qs =>
      let r := SFEState.backdoor qs.1 qs.2
      ((sfeBackPort n).reply r.1, codec.enc r.2)
  have hdec : ComputableInPolyTime decFn (encProd encBits encBits)
      (encProd (sfeBackPort n).query codec.enc) := by
    rw [finiteWordCodec_enc]
    exact ((sfeBackPort n).queryDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.fst encBits encBits)).prod
      ((computable_finiteWordCodec_decode _).comp (ComputableInPolyTime.snd encBits encBits))
  have hstep : ComputableInPolyTime stepFn
      (encProd (sfeBackPort n).query codec.enc) (encProd encBits encBits) :=
    ComputableInPolyTime.of_finite stepFn
  exact (hstep.comp hdec).isPPTOn.congr fun x => by
    simp only [IdealFunctionality.wordStep, StateT.run, decFn, stepFn]
    rfl

private noncomputable def fsfeCircuitPPTCertificate (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).PPTCertificate
      (sfePartyPort n wIn wOut) (sfeBackPort n) :=
  have : Finite (SFEState n (BitString wIn)) := finite_sfeState n wIn
  have : Nonempty (SFEState n (BitString wIn)) := ⟨{}⟩
  have : Finite (SFEInput (BitString wIn)) := finite_sfeInput wIn
  have : Finite (SFEBackdoor n) := finite_sfeBackdoor n
  let codec := finiteWordCodec (SFEState n (BitString wIn))
  { stateCodec := codec
    init := (ComputableInPolyTime.const (codec.enc ({} : SFEState n (BitString wIn)))).isPPTOn
    onInput := fsfe_onInput_isPPT n wIn wOut C
    onBackdoor := fsfe_onBackdoor_isPPT n wIn
    normalize := by
      rw [finiteWordCodec_enc (SFEState n (BitString wIn))]
      exact (computable_finiteWordCodec_decode (SFEState n (BitString wIn))).encoding_comp
    growth := fun _ => maxEncFiniteLen (SFEState n (BitString wIn))
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ _ _ => by
      rw [finiteWordCodec_enc (SFEState n (BitString wIn))]
      exact (length_encFinite_le (S := SFEState n (BitString wIn)) _).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ _ _ => by
      rw [finiteWordCodec_enc (SFEState n (BitString wIn))]
      exact (length_encFinite_le (S := SFEState n (BitString wIn)) _).trans (Nat.le_add_left _ _) }

/-- `fsfe (MPC.circuitFunctionality n wIn wOut C)` is uniform strict PPT over
`sfePartyPort n wIn wOut` and `sfeBackPort n` (`[NeZero n]`). -/
theorem fsfe_circuitFunctionality_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).IsPPT
      (sfePartyPort n wIn wOut) (sfeBackPort n) :=
  ⟨fsfeCircuitPPTCertificate n wIn wOut C⟩

/-- The ideal protocol `(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` is uniform
strict PPT over `sfePartyPort n wIn wOut` and `sfeBackPort n` (`[NeZero n]`). -/
theorem fsfe_circuitFunctionality_toProtocol_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol.IsPPT
      (sfePartyPort n wIn wOut) (sfeBackPort n) :=
  (fsfe_circuitFunctionality_isPPT n wIn wOut C).toProtocol

/-- Constant reply-length bound for `(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` on
`WordInterface.protocol (sfePartyPort n wIn wOut) (sfeBackPort n)`. -/
theorem fsfe_circuitFunctionality_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      WordInterface.empty
      (WordInterface.protocol (sfePartyPort n wIn wOut) (sfeBackPort n)) := by
  refine ⟨fun _ => max (wOut + 2) (4 * n + 8), PolyBounded.const _, fun p q s y _ => ?_⟩
  dsimp only
  rcases q with ⟨i, x⟩ | bq
  · exact (length_sfePartyPort_reply_le n wIn wOut y.1).trans (le_max_left _ _)
  · exact (length_sfeBackPort_reply_le n y.1).trans (le_max_right _ _)

/-! ### Strict-PPT certificates for `fAuthGMWBounded` -/

private noncomputable def fAuthGMWBoundedPPTCertificate (n M : ℕ) [NeZero n] :
    (fAuthGMWBounded n M).PPTCertificate (authGMWPartyPort n) (authGMWBackPort n) :=
  have : Finite (BoundedAuthState n M) := finite_boundedAuthState n M
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  let codec := finiteWordCodec (BoundedAuthState n M)
  { stateCodec := codec
    init := (ComputableInPolyTime.const (codec.enc {})).isPPTOn
    onInput := fAuthGMWBounded_onInput_isPPT n M
    onBackdoor := fAuthGMWBounded_onBackdoor_isPPT n M
    normalize := by
      rw [finiteWordCodec_enc (BoundedAuthState n M)]
      exact (computable_finiteWordCodec_decode (BoundedAuthState n M)).encoding_comp
    growth := fun _ => maxEncFiniteLen (BoundedAuthState n M)
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ _ _ => by
      rw [finiteWordCodec_enc (BoundedAuthState n M)]
      exact (length_encFinite_le (S := BoundedAuthState n M) _).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ _ _ => by
      rw [finiteWordCodec_enc (BoundedAuthState n M)]
      exact (length_encFinite_le (S := BoundedAuthState n M) _).trans (Nat.le_add_left _ _) }

/-- `fAuthGMWBounded n M` is uniform strict PPT over `authGMWPartyPort n` and
`authGMWBackPort n` (`[NeZero n]`). -/
theorem fAuthGMWBounded_isPPT (n M : ℕ) [NeZero n] :
    (fAuthGMWBounded n M).IsPPT (authGMWPartyPort n) (authGMWBackPort n) :=
  ⟨fAuthGMWBoundedPPTCertificate n M⟩

private theorem fAuthGMWBounded_handle_isPPT (n M : ℕ) [NeZero n]
    [Finite (BoundedAuthState n M)] [Nonempty (BoundedAuthState n M)] :
    let iE := WordInterface.protocol (authGMWPartyPort n) (authGMWBackPort n)
    IsOraclePPTOn (Operation := Empty)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fAuthGMWBounded n M).toProtocol WordInterface.empty iE
        (fun _ _ => finiteWordCodec (BoundedAuthState n M)) x.1 x.2.1 x.2.2) := by
  let codec := finiteWordCodec (BoundedAuthState n M)
  let iE := WordInterface.protocol (authGMWPartyPort n) (authGMWBackPort n)
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (fAuthGMWBounded n M).toProtocol WordInterface.empty iE
      (fun _ _ => codec) x.1 (ch, x.2.1.2) x.2.2)
    ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))) ?_
  have harg : ComputableInPolyTime
      (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (x.2.1.2, x.2.2))
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) :=
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  intro ch
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · have hp : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
        (IdealFunctionality.wordStep (authGMWPartyPort n) codec fun q =>
          (fAuthGMWBounded n M).onInput q.1 q.2) := fAuthGMWBounded_onInput_isPPT n M
    have hcomp := (IsPPTOn.isOraclePPTOn (Operation := Empty) hp).preprocess harg
    exact hcomp.congr fun x _ _ _ => by
      have hdec₁ : iE.decodeQuery (.inl ()) x.2.1.2 =
          .inl ((authGMWPartyPort n).queryDecoder.decode x.2.1.2) := rfl
      dsimp only [wordHandle, IdealFunctionality.wordStep, IdealFunctionality.toProtocol,
        StateT.run]
      rw [hdec₁, ProbOracleComp.lowerWith_sample]
      erw [ProbOracleComp.runWith_sample]
  · have hp : IsPPTOn (encProd encBits encBits) (encProd encBits encBits)
        (IdealFunctionality.wordStep (authGMWBackPort n) codec
          (fAuthGMWBounded n M).onBackdoor) := fAuthGMWBounded_onBackdoor_isPPT n M
    have hcomp := (IsPPTOn.isOraclePPTOn (Operation := Empty) hp).preprocess harg
    exact hcomp.congr fun x _ _ _ => by
      have hdec₂ : iE.decodeQuery (.inr ()) x.2.1.2 =
          .inr ((authGMWBackPort n).queryDecoder.decode x.2.1.2) := rfl
      dsimp only [wordHandle, IdealFunctionality.wordStep, IdealFunctionality.toProtocol,
        StateT.run]
      rw [hdec₂, ProbOracleComp.lowerWith_sample]
      erw [ProbOracleComp.runWith_sample]

/-- The ideal protocol `(fAuthGMWBounded n M).toProtocol` admits a concrete strict-PPT certificate
over `authGMWPartyPort n` and `authGMWBackPort n` (`[NeZero n]`). -/
private noncomputable def fAuthGMWBoundedToProtocolCert (n M : ℕ) [NeZero n] :
    PPTCertificate (fAuthGMWBounded n M).toProtocol WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWBackPort n)) :=
  have : Finite (BoundedAuthState n M) := finite_boundedAuthState n M
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  let codec := finiteWordCodec (BoundedAuthState n M)
  { codec _ _ := codec
    init := (ComputableInPolyTime.const (codec.enc {})).isPPTOn
    handle := fAuthGMWBounded_handle_isPPT n M
    normalize := computable_finiteWordCodec_normalize (BoundedAuthState n M)
    growth _ _ := maxEncFiniteLen (BoundedAuthState n M)
    growth_poly := PolyBounded.const _
    preserve p req s result h := by
      obtain ⟨y, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      rw [finiteWordCodec_enc (BoundedAuthState n M)]
      exact (length_encFinite_le (S := BoundedAuthState n M) y.2).trans (Nat.le_add_left _ _) }

/-- The ideal protocol `(fAuthGMWBounded n M).toProtocol` is uniform strict PPT over
`authGMWPartyPort n` and `authGMWBackPort n` (`[NeZero n]`). -/
theorem fAuthGMWBounded_toProtocol_isPPT (n M : ℕ) [NeZero n] :
    (fAuthGMWBounded n M).toProtocol.IsPPT (authGMWPartyPort n) (authGMWBackPort n) :=
  ⟨fAuthGMWBoundedToProtocolCert n M⟩

private theorem fAuthGMWBounded_routed_isReplyBounded (n M : ℕ) [NeZero n] :
    Machine.IsReplyBounded
      (fun κ Cset => corruptRouter Cset ((fAuthGMWBounded n M).toProtocol κ Cset))
      WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWNetPort n)) := by
  refine ⟨fun _ => 2 * n + 11, PolyBounded.const _, fun p q s y _ => ?_⟩
  dsimp only
  rcases q with ⟨i, x⟩ | q'
  · exact (length_authGMWPartyPort_reply_le n y.1).trans (by omega)
  · exact length_authGMWNetPort_reply_le n y.1

/-! ### Strict-PPT certificates for `maliciousGMWAuthHybrid` and `maliciousGMWAuthBoundedProtocol`
-/

private noncomputable def maliciousGMWAuthHybridCert (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut) gmwAuthUnitPort) where
  codec _ _ := finiteWordCodec (Fin n → Bool)
  init :=
    (ComputableInPolyTime.const ((finiteWordCodec (Fin n → Bool)).enc (fun _ => false))).isPPTOn
  handle := maliciousGMWAuthHybrid_handle_isOraclePPT n wIn wOut C
  normalize := computable_finiteWordCodec_normalize (Fin n → Bool)
  growth _ _ := maxEncFiniteLen (Fin n → Bool)
  growth_poly := PolyBounded.const _
  preserve p req s result h := by
    obtain ⟨y, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    rw [finiteWordCodec_enc (Fin n → Bool)]
    exact (length_encFinite_le (S := Fin n → Bool) y.2).trans (Nat.le_add_left _ _)

/-- `maliciousGMWAuthHybrid n wIn wOut C` is uniform strict PPT over `sfePartyPort n wIn wOut`,
`gmwAuthUnitPort`, and `authGMWPartyPort n` (`[NeZero n]`). -/
theorem maliciousGMWAuthHybrid_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthHybrid n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) gmwAuthUnitPort (authGMWPartyPort n) :=
  ⟨maliciousGMWAuthHybridCert n wIn wOut C⟩

/-- Constant reply-length bound for `maliciousGMWAuthHybrid n wIn wOut C`. -/
theorem maliciousGMWAuthHybrid_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut) gmwAuthUnitPort) := by
  refine ⟨fun _ => wOut + 2, PolyBounded.const _, fun p q s y _ => ?_⟩
  dsimp only
  rcases q with ⟨i, x⟩ | ⟨⟩
  · exact length_sfePartyPort_reply_le n wIn wOut y.1
  · simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, gmwAuthUnitPort,
      WordPort.ofDecoder]

/-- Bounded-capacity version of `maliciousGMWAuthProtocol n wIn wOut C` composing
`maliciousGMWAuthHybrid n wIn wOut C` with the bounded functionality
`(fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol`, having identical `UC.exec` law and a
direct finite-state `Protocol.IsPPT` certificate. -/
@[expose] def maliciousGMWAuthBoundedProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol

/-- `maliciousGMWAuthBoundedProtocol n wIn wOut C` is uniform strict PPT over
`sfePartyPort n wIn wOut` and `gmwAuthComposeNetPort n` (`[NeZero n]`). -/
theorem maliciousGMWAuthBoundedProtocol_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthBoundedProtocol n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (gmwAuthComposeNetPort n) := by
  have : Finite (BoundedAuthState n (gmwCapVal n wIn wOut C)) :=
    finite_boundedAuthState n (gmwCapVal n wIn wOut C)
  have : Nonempty (BoundedAuthState n (gmwCapVal n wIn wOut C)) := ⟨{}⟩
  let certSub := (fAuthGMWBoundedToProtocolCert n (gmwCapVal n wIn wOut C)).routeCorrupt
    (WordPort.computable_partyIndex (authGMWInputPort n))
  have hhybCert : PPTCertificate
      (fun κ Cset => UC.hybridWrap (maliciousGMWAuthHybrid n wIn wOut C κ Cset))
      (WordInterface.protocol (authGMWPartyPort n) (authGMWNetPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut) (gmwAuthComposeNetPort n)) :=
    (maliciousGMWAuthHybridCert n wIn wOut C).hybridWrap (nq := authGMWNetPort n)
  have hbdSt : ∀ (p : PPTParam n)
      (q : (Fin n × AuthGMWInput n) ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (s : (corruptRouter p.corrupted
        ((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol p.secParam p.corrupted)).State)
      (y : ((protocolSpec n (AuthGMWInput n) AuthGMWOutput
        (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) q) ×
          (corruptRouter p.corrupted
            ((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol p.secParam
              p.corrupted)).State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (((corruptRouter p.corrupted
          ((fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol p.secParam
            p.corrupted)).handle q).run s)) →
      ((certSub.codec p.secParam p.corrupted).enc y.2).length ≤
        max (maxEncFiniteLen (BoundedAuthState n (gmwCapVal n wIn wOut C)))
          ((certSub.codec p.secParam p.corrupted).enc s).length := fun p q s y _ => by
    dsimp only [certSub, PPTCertificate.routeCorrupt, fAuthGMWBoundedToProtocolCert]
    rw [finiteWordCodec_enc (BoundedAuthState n (gmwCapVal n wIn wOut C))]
    exact (length_encFinite_le (S := BoundedAuthState n (gmwCapVal n wIn wOut C)) y.2).trans
      (le_max_left _ _)
  exact hhybCert.isPPT_comp_of_replyBounded_boundedState certSub
    (fAuthGMWBounded_routed_isReplyBounded n (gmwCapVal n wIn wOut C))
    (fun _ => maxEncFiniteLen (BoundedAuthState n (gmwCapVal n wIn wOut C)))
    (PolyBounded.const _) hbdSt

/-- Constant reply-length bound for `maliciousGMWAuthBoundedProtocol n wIn wOut C`. -/
theorem maliciousGMWAuthBoundedProtocol_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthBoundedProtocol n wIn wOut C)
      WordInterface.empty
      (WordInterface.protocol (sfePartyPort n wIn wOut) (gmwAuthComposeNetPort n)) := by
  refine ⟨fun _ => max (wOut + 2) (2 * n + 12), PolyBounded.const _, fun p q s y _ => ?_⟩
  dsimp only
  rcases q with ⟨i, x⟩ | qNet
  · exact (length_sfePartyPort_reply_le n wIn wOut y.1).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      gmwAuthComposeNetPort, WordPort.sum]
    rcases y.1 with ⟨⟩ | rSub
    · simp [gmwAuthUnitPort, WordPort.ofDecoder]
    · change (true :: (authGMWNetPort n).reply rSub).length ≤ 2 * n + 12
      rw [List.length_cons]
      exact Nat.succ_le_succ (length_authGMWNetPort_reply_le n rSub)

/-! ### Strict-PPT certificates for `maliciousGMWAuthSim` and arbitrary `compSim` -/

private noncomputable def maliciousGMWAuthSimCert (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwAuthIdealNetPort n wIn wOut))
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) :=
  let M := gmwCapVal n wIn wOut C
  have : Finite (BoundedAuthState n M) := finite_boundedAuthState n M
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  { codec _ _ := finiteWordCodec (BoundedAuthState n M)
    init := (ComputableInPolyTime.const ((finiteWordCodec (BoundedAuthState n M)).enc {})).isPPTOn
    handle := maliciousGMWAuthSim_handle_isOraclePPT n wIn wOut C
    normalize := computable_finiteWordCodec_normalize (BoundedAuthState n M)
    growth _ _ := maxEncFiniteLen (BoundedAuthState n M)
    growth_poly := PolyBounded.const _
    preserve p req s result h := by
      obtain ⟨y, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      rw [finiteWordCodec_enc (BoundedAuthState n M)]
      exact (length_encFinite_le (S := BoundedAuthState n M) y.2).trans (Nat.le_add_left _ _) }

/-- Constant reply-length bound for `maliciousGMWAuthSim n wIn wOut C` (#1212; static-corruption,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthSim_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwAuthIdealNetPort n wIn wOut))
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) :=
  ⟨fun _ => max wOut (2 * n) + 13, PolyBounded.const _, fun _ _ _ y _ =>
    length_gmwAuthRealNetPort_reply_le n wIn wOut y.1⟩

/-- `maliciousGMWAuthSim n wIn wOut C` is uniform strict PPT over `gmwAuthIdealNetPort n wIn wOut`
and `gmwAuthRealNetPort n wIn wOut` (#1212; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). -/
theorem maliciousGMWAuthSim_isPPT (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthSim n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (gmwAuthRealNetPort n wIn wOut) :=
  ⟨maliciousGMWAuthSimCert n wIn wOut C⟩

/-- Composing `maliciousGMWAuthSim n wIn wOut C` with any uniform strict-PPT real adversary `A`
yields a uniform strict-PPT ideal adversary `compSim (maliciousGMWAuthSim n wIn wOut C) A` with no
admissibility condition on `A` (#1212; static-corruption, pull-based word model, not ITM UC
[Canetti2020]). -/
theorem isPPT_compSim_maliciousGMWAuthSim (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R}
    (hA : A.IsPPT (gmwAuthRealNetPort n wIn wOut) ctl) :
    (compSim (maliciousGMWAuthSim n wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) ctl := by
  let M := gmwCapVal n wIn wOut C
  have : Finite (BoundedAuthState n M) := finite_boundedAuthState n M
  have : Nonempty (BoundedAuthState n M) := ⟨{}⟩
  obtain ⟨certA⟩ := hA
  refine certA.isPPT_comp_of_replyBounded_boundedState (maliciousGMWAuthSimCert n wIn wOut C)
    (maliciousGMWAuthSim_isReplyBounded n wIn wOut C)
    (fun _ => maxEncFiniteLen (BoundedAuthState n M)) (PolyBounded.const _) fun p q s y _ => ?_
  dsimp only [maliciousGMWAuthSimCert]
  rw [finiteWordCodec_enc (BoundedAuthState n M)]
  exact (length_encFinite_le (S := BoundedAuthState n M) y.2).trans (le_max_left _ _)

end Cslib.Crypto.Protocols.UC

end
