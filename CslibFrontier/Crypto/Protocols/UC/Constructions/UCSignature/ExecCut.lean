/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.StateCodec
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped Target Hardening for the UC Signature Realization

Advancing `#10521` (and still subject to `#5293` and `#8377`; see the model boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean`, the signature
protocol `sigProtocol S` emulates the ideal signature functionality `fsig.toProtocol` from
`sigSource S ctl` into the uncapped target profile `sigTarget Q R := Profile.all sigIdealNetPort`.
Because `sigTarget` imposes no `Computational.ExecCap` (`AdversaryCap` or `ProtocolCap`) on the
untruncated ideal execution, it does not exclude environment–simulator echo-doubling loops on
unbounded control ports or self-echoing ideal simulators against `fsig`, and it does not supply
`Computational.Witness.isPPT_ideal_exec` (`#10521`).

This module introduces:

* the scheme-, protocol-, simulator-, adversary- (on `tester`), and corruption-set-independent
  source profile `sigExecCutSource ctl`, requiring `AdversaryRequestCostBounded` on adversaries
  (no `SteadyAdversaryAdmissible` needed because `compSim_sigSim_isPPT` holds for every strict-PPT
  adversary) and a uniform polynomial-time computable unary bound on the environment's total
  per-run `WordInterface.requestCost`;
* the `Computational.Profile.execCut`-hardened ideal target profile `sigExecCutTarget ctl` over
  `fsig.toProtocol` on `(sigPartyPort, sigBackPort)`;
* a uniform strict-PPT certificate `fsig_isPPT` for single-session `fsig` over
  `(sigPartyPort, sigBackPort)`, reusing `UCSignature.StateCodec`;
* general ideal-side `execCap_fsig_of_cost` (for any strict-PPT `AdversaryRequestCostBounded` ideal
  adversary), simulator-specific `execCap_fsig_sigSim_of_cost` and
  `execCap_fsig_compSim_sigSim_of_cost`, and real-side `execCap_sigProtocol_of_cost` (which derives
  `sigSource`'s `ProtocolCap` from `AdversaryRequestCostBounded` and the environment's
  `requestCost` bound, eliminating any protocol- or scheme-dependent condition from
  `sigExecCutSource`);
* `Profile.execCut`-hardened `sig_execCut_dummy_witness`, `sig_execCut_witness`, and
  `sig_emulatesOn_execCut`, together with closed uniform strict-PPT output laws
  `isPPT_ideal_exec_sig_execCut` and `isPPT_real_exec_sig_execCut` for both untruncated executions.

## Why `sigSim S` uses a reachable invariant instead of `AdversaryRequestCostBounded`

`AdversaryRequestCostBounded sigIdealNetPort sigRealNetPort (sigSim S)` is false for every
`S : WordSignatureScheme`, for two independent reasons: (1) `AdversaryRequestCostBounded`
quantifies over arbitrary states `(pk, sk) : List Bool × List Bool`, whereas `.inr .tickKeyGen`
emits `.deliverKeyGen pk` of length `pk.length + 4`; (2) `OracleComp.IsCostBounded` quantifies over
arbitrary oracle replies to `.pollSign`, whereas `.inr .tickSign` signs the returned message and
emits `.deliverSign sig`. Against `corruptRouter C (fsig.toProtocol κ C)` along a
`requestCost`-bounded environment, however, `(pk, sk)` is sampled from `S.keyGen κ`, every message
stored in `pendingSign` and every triple stored in `pendingVerify` comes from a bounded query, and
every signature delivered by `sigSim S` comes from `S.sign sk msg` on such a message. A four-field
reachable invariant (`SigStateBounded`) therefore caps every reply of `fsig` in polynomial time.

## Scope and model boundary

Every result lives in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, and is neither
unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation` nor the interactive
Turing machine UC theorem of [Canetti2004] (Section 2.3, Theorem 2) or [Canetti2020]:

* **Adversaries (`#5293`):** `sigExecCutSource` restricts general adversaries to
  `AdversaryRequestCostBounded sigRealNetPort ctl A` (strictly weaker than
  `SteadyAdversaryAdmissible`; `dummyAdversary` satisfies it via
  `sigExecCutSource_eligible_dummy`).
* **Environments (`#10521`):** admitted environments carry a uniform polynomial-time computable
  unary bound on total per-run `WordInterface.requestCost` over all (possibly untruncated) oracle
  replies, excluding environments whose outgoing query lengths depend on untruncated replies.
* **Corrupted signer sealed-key caveat (`#8377`):** as in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean` and
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean`, a corrupted signer
  (`0 ∈ C`) is controlled only through its party inputs with `(pk, sk)` sealed inside
  `sigResource S`; it neither learns `sk` nor chooses `pk`.
* **Pull-based scheduling and auxiliary input (`#8377`):** all operations are three-step pull
  exchanges scheduled by the adversary (`tickKeyGen`, `tickSign`, `tickVerify`), and
  `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigExecCutSource`: scheme- and simulator-independent source profile
  with `AdversaryRequestCostBounded` adversaries and polynomial-time `requestCost`-bounded
  environments.
* `Cslib.Crypto.Protocols.UC.sigExecCutTarget`: `Computational.Profile.execCut` ideal target
  profile for `fsig.toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigExecCutSource_eligible_dummy`: `dummyAdversary` is eligible in
  `sigExecCutSource sigRealNetPort`.
* `Cslib.Crypto.Protocols.UC.fsig_isPPT`: uniform strict-PPT certificate for `fsig`.
* `Cslib.Crypto.Protocols.UC.execCap_fsig_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fsig_sigSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fsig_compSim_sigSim_of_cost`: ideal-side `ExecCap` bounds.
* `Cslib.Crypto.Protocols.UC.execCap_sigProtocol_of_cost`: real-side `ExecCap` bound deriving
  `sigSource` test admission from `sigExecCutSource`.
* `Cslib.Crypto.Protocols.UC.sig_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.sig_execCut_witness`,
  `Cslib.Crypto.Protocols.UC.sig_emulatesOn_execCut`: `Profile.execCut`-hardened witnesses and
  `Computational.EmulatesOn` for `sigProtocol S` realizing `fsig.toProtocol`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_sig_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_sig_execCut`: closed uniform strict-PPT output laws
  for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision (Cryptology ePrint Archive, Report 2003/239), Sections 2.2 and 2.3,
  Theorem 2.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): scheme-, protocol-, simulator-, and
corruption-set-independent source profile for `sigProtocol S` at control port `ctl` (`#10521`,
`#5293`, `#8377`). Adversaries satisfy `AdversaryRequestCostBounded` (no steadiness requirement),
and environments carry a uniform polynomial-time computable unary bound on their total per-run
`WordInterface.requestCost` over all oracle replies; `sigSource`'s `ProtocolCap` is derived from
these conditions by `execCap_sigProtocol_of_cost`. -/
@[expose] def sigExecCutSource {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 SigInput SigOutput SigNetQ Unit Q R where
  network := sigRealNetPort
  adversary A := AdversaryRequestCostBounded sigRealNetPort ctl A
  tester _ _ Z :=
    ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.Profile.execCut`-hardened ideal target
profile for `fsig.toProtocol` at control port `ctl` (`#10521`), on `(sigPartyPort, sigBackPort)`
(whose routed network port is `sigIdealNetPort = (sigTarget Q R).network`). Unlike `sigTarget`, it
enforces full ideal-side `Computational.ExecCap` (`AdversaryCap` and `ProtocolCap`) on every
admitted test and supplies the target premise of `Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def sigExecCutTarget {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 SigInput SigOutput SigBackQ SigBackR Q R :=
  Computational.Profile.execCut sigPartyPort sigBackPort ctl fsig.toProtocol

/-- Library infrastructure (no cited result): `dummyAdversary` is eligible in
`sigExecCutSource sigRealNetPort`. -/
theorem sigExecCutSource_eligible_dummy :
    (sigExecCutSource sigRealNetPort).Eligible sigRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)) := by
  refine ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort,
    fun _ w => (sigRealNetPort.query (sigRealNetPort.queryDecoder.decode w)).length + 1, ?_,
    fun p w s => ?_⟩
  · have hcomp : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          (sigRealNetPort.query (sigRealNetPort.queryDecoder.decode x.2)).length + 1)
        (encProd (encPPTParam 2) encBits) encUnary := by
      have _ := sigRealNetPort.queryDecoder.computableInPolyTime.encoding_comp
      realize_ppt
    exact hcomp.polyBounded
  · exact ((OracleComp.IsCostBounded.query
      (Sum.inr (sigRealNetPort.queryDecoder.decode w))).bind
      fun a => OracleComp.IsCostBounded.pure (a, s) 0).mono (Nat.add_zero _).le

/-! ### 2. Uniform strict-PPT certificate for `fsig` and general `ExecCap` -/

private theorem fsig_preserve_onInput (req : List Bool) (s : SigState)
    (res : Option SigOutput × SigState)
    (hres : res ∈ (ProbComp.eval ((fsig.onInput (sigPartyPort.queryDecoder.decode req).1
      (sigPartyPort.queryDecoder.decode req).2).run s)).support) :
    (encSigState res.2).length ≤ (encSigState s).length +
      (12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode req)).length +
        (sigBackPort.query (sigBackPort.queryDecoder.decode req)).length) + 12) := by
  let q := sigPartyPort.queryDecoder.decode req
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hres)
  have h1 := length_encSigState_fsigOnInput_le q.1 q.2 s
  have h2 := sigInputWordSize_le_query q.2
  have h3 := length_sigIOPort_query_le_party q
  dsimp only [q] at h1 h2 h3 ⊢
  omega

private theorem fsig_preserve_onBackdoor (req : List Bool) (s : SigState)
    (res : SigBackR × SigState)
    (hres : res ∈ (ProbComp.eval
      ((fsig.onBackdoor (sigBackPort.queryDecoder.decode req)).run s)).support) :
    (encSigState res.2).length ≤ (encSigState s).length +
      (12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode req)).length +
        (sigBackPort.query (sigBackPort.queryDecoder.decode req)).length) + 12) := by
  let b := sigBackPort.queryDecoder.decode req
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp (ProbComp.eval_pure _ ▸ hres)
  have h1 := length_encSigState_fsigOnBackdoor_le b s
  dsimp only [b] at h1 ⊢
  omega

/-- Library infrastructure (no cited result): single-session `fsig` is uniform strict PPT over
`sigPartyPort` and `sigBackPort` in this library's word model (yielding `fsig.toProtocol.IsPPT`
via `IdealFunctionality.IsPPT.toProtocol`). -/
theorem fsig_isPPT : fsig.IsPPT sigPartyPort sigBackPort := by
  let codec : WordCodec SigState := .ofDecoder sigStateDecoder
  refine ⟨{
    stateCodec := codec
    init := (show ComputableInPolyTime
        (fun p : ℕ × Finset (Fin 2) => encSigState { signerCorrupt := decide ((0 : Fin 2) ∈ p.2) })
        (encProd encUnary (encFinite (Finset (Fin 2)))) encBits from
      (ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Finset (Fin 2)))
        (tag := fun p : ℕ × Finset (Fin 2) => p.2)
        (branch := fun C _ => encSigState { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
        (by fun_prop) fun C => .const _)).isPPTOn.congr fun _ => by
      simp only [fsig, codec, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rfl
    onInput := (show ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let q := sigPartyPort.queryDecoder.decode p.1
          let r := fsigOnInput q.1 q.2 (sigStateDecoder.decode p.2)
          (sigPartyPort.reply r.1, encSigState r.2))
        (encProd encBits encBits) (encProd encBits encBits) from by
      have _ := computable_fsigOnInput
      realize_ppt).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fsig, codec, ProbComp.eval_pure]
      rfl
    onBackdoor := (show ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let r := fsigOnBackdoor (sigBackPort.queryDecoder.decode p.1) (sigStateDecoder.decode p.2)
          (sigBackPort.reply r.1, encSigState r.2))
        (encProd encBits encBits) (encProd encBits encBits) from by
      have _ := computable_fsigOnBackdoor
      realize_ppt).isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fsig, codec, ProbComp.eval_pure]
      rfl
    normalize := sigStateDecoder.computableInPolyTime.encoding_comp
    growth := fun w =>
      12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length +
        (sigBackPort.query (sigBackPort.queryDecoder.decode w)).length) + 12
    growth_poly := by
      simpa only [encBits_apply, encUnary_apply, List.length_replicate] using
        (by realize_ppt : ComputableInPolyTime
          (fun w : List Bool =>
            12 * ((sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length +
              (sigBackPort.query (sigBackPort.queryDecoder.decode w)).length) + 12)
          encBits encUnary).polyBounded_length
    preserve_onInput := fsig_preserve_onInput
    preserve_onBackdoor := fsig_preserve_onBackdoor }⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
simulator `Sim` satisfying `AdversaryRequestCostBounded` carries full `Computational.ExecCap`
against `fsig.toProtocol` (`#10521`), with no scheme or steadiness assumptions. -/
theorem execCap_fsig_of_cost {Q R : Type} {ctl : WordPort Q R}
    {Sim : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR Q R}
    (hSim : Sim.IsPPT sigIdealNetPort ctl)
    (hSimCost : AdversaryRequestCostBounded sigIdealNetPort ctl Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 SigInput SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigBackPort ctl fsig.toProtocol Sim C Z :=
  ⟨(hSim.liftAdversary (party := sigPartyPort)).replyCapOn_of_cost C Z hCost,
    (fsig_isPPT.toProtocol.corruptRouter
      (WordPort.computable_partyIndex sigIOPort)).replyCapOn_of_cost C
      (absorbAdversary C Sim Z)
      (hasPolyRequestCost_absorbAdversary sigPartyPort sigIdealNetPort ctl hSimCost C Z hCost)⟩

/-! ### 3. Key/signature length bounds and ideal-side `ExecCap` for `sigSim S` -/

/-- Explicit polynomial-time unary bounds on generated key lengths and signature lengths of `S`,
with the signature bound monotone in the message-length argument. -/
private theorem exists_key_sign_bounds (S : WordSignatureScheme) :
    ∃ (keyBound : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ),
      ComputableInPolyTime keyBound encUnary encUnary ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2) (encProd encUnary encUnary)
        encUnary ∧
      (∀ κ L₁ L₂, L₁ ≤ L₂ → sigBound κ L₁ ≤ sigBound κ L₂) ∧
      (∀ κ keys, keys ∈ (ProbComp.eval (S.keyGen κ)).support →
        keys.1.length ≤ keyBound κ ∧
        ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
          sig.length ≤ sigBound κ msg.length) := by
  obtain ⟨ck, dk, hlenk⟩ := S.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := S.sign_ppt.length_le
  refine ⟨fun κ => ck * (κ + 1) ^ dk,
    fun κ L => cs * (2 * (ck * (κ + 1) ^ dk) + L + 2) ^ ds, by fun_prop, by fun_prop,
    fun κ L₁ L₂ hL => Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds),
    fun κ keys hkeys => ?_⟩
  have hk := hlenk κ keys hkeys
  rw [length_encProd] at hk
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hk
  have h1 : keys.1.length ≤ ck * (κ + 1) ^ dk := by omega
  have h2 : keys.2.length ≤ ck * (κ + 1) ^ dk := by omega
  refine ⟨h1, fun msg sig hsig => (hlens (keys.2, msg) sig hsig).trans
    (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left ?_ ds))⟩
  rw [length_encProd]
  simp only [encBits_apply]
  omega

/-- Reachable field-length invariant on `SigState` during interaction with `sigSim S`. -/
private structure SigStateBounded (L_msg L_pk L_sig : ℕ) (s : SigState) : Prop where
  vk : ∀ pk, s.vk = some pk → pk.length ≤ L_pk
  pendingSign : ∀ msg, s.pendingSign = some msg → msg.length ≤ L_msg
  sigOut : ∀ sig, s.sigOut = some sig → sig.length ≤ L_sig
  pendingVerify : ∀ pk m sig, s.pendingVerify = some (pk, m, sig) →
    (encSigVerifyTriple (pk, m, sig)).length ≤ L_msg

private theorem sigSlots_onInput_bounded {L_msg L_pk L_sig : ℕ} {i : Fin 2} {x : SigInput}
    {p : SigSlots} {vk : Option (List Bool)}
    (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    (hvk : ∀ pk, vk = some pk → pk.length ≤ L_pk)
    (hpSign : ∀ msg, p.pendingSign = some msg → msg.length ≤ L_msg)
    (hSigOut : ∀ sig, p.sigOut = some sig → sig.length ≤ L_sig) :
    (sigPartyPort.reply (p.onInput vk i x).1).length ≤ max L_pk (max L_sig L_msg) + 5 ∧
      (∀ msg, (p.onInput vk i x).2.pendingSign = some msg → msg.length ≤ L_msg) ∧
      (∀ sig, (p.onInput vk i x).2.sigOut = some sig → sig.length ≤ L_sig) := by
  have hx : (sigIOPort.query x).length ≤ L_msg :=
    (length_sigIOPort_query_le_party (i, x)).trans hq
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, ↓reduceIte, SigSlots.onSigner]
    · split_ifs <;> exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · refine ⟨?_, hpSign, hSigOut⟩
      cases h : vk with
      | none => simp [uc_sig_simps]
      | some pk => have := hvk pk h; simp only [Option.map_some, uc_sig_simps]; omega
    · split_ifs
      · refine ⟨by simp [uc_sig_simps], fun m hm => ?_, (fun _ h => by cases h)⟩
        cases hm
        exact (Nat.le_add_right msg.length 3).trans hx
      · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · refine ⟨?_, hpSign, hSigOut⟩
      cases h : p.sigOut with
      | none => simp [uc_sig_simps]
      | some sig => have := hSigOut sig h; simp only [Option.map_some, uc_sig_simps]; omega
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte, SigSlots.onVerifier]
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · split_ifs <;> exact ⟨by simp [uc_sig_simps], hpSign, hSigOut⟩
    · refine ⟨?_, hpSign, hSigOut⟩
      cases p.verifyOut <;> simp only [Option.map_none, Option.map_some, uc_sig_simps] <;> omega

private theorem sigSlots_onInput_pendingVerify_bounded {L_msg : ℕ} {i : Fin 2} {x : SigInput}
    {p : SigSlots} {vk : Option (List Bool)}
    (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    (hpVer : ∀ pk m sig, p.pendingVerify = some (pk, m, sig) →
      (encSigVerifyTriple (pk, m, sig)).length ≤ L_msg) :
    ∀ pk m sig, (p.onInput vk i x).2.pendingVerify = some (pk, m, sig) →
      (encSigVerifyTriple (pk, m, sig)).length ≤ L_msg := by
  have hx : (sigIOPort.query x).length ≤ L_msg :=
    (length_sigIOPort_query_le_party (i, x)).trans hq
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, ↓reduceIte, SigSlots.onSigner] <;>
      (try split_ifs) <;> exact hpVer
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte, SigSlots.onVerifier]
    · exact hpVer
    · exact hpVer
    · exact hpVer
    · exact hpVer
    · split_ifs
      · intro pk' m' s' h
        cases h
        exact (Nat.le_add_right (encSigVerifyTriple (pk, msg, sig)).length 5).trans hx
      · exact hpVer
    · exact hpVer

private theorem repliesFitOn_bind_sample_of_support {ιI ιE α β State : Type}
    {I : ιI → Type} {E : ιE → Type} {M : Machine I E} {iI : WordInterface I}
    {iE : WordInterface E} {b L : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {p : ProbComp α} {k : α → ProbOracleComp E β} {s : M.State} {sO : State}
    (hk : ∀ a ∈ p.eval.support, RepliesFitOn M iI iE b L o (k a) s sO) :
    RepliesFitOn M iI iE b L o (ProbOracleComp.sample p >>= k) s sO := by
  induction p with
  | pure a =>
    change RepliesFitOn M iI iE b L o (pure a >>= k) s sO
    rw [pure_bind]
    exact hk a ((PMF.mem_support_pure_iff _ _).mpr rfl)
  | liftBind m cont ih =>
    change RepliesFitOn M iI iE b L o
      ((ProbOracleComp.sample (ProbComp.unifFin m) >>= fun u =>
        ProbOracleComp.sample (cont u)) >>= k) s sO
    rw [bind_assoc]
    refine .coin fun u => ih u fun a ha => hk a ?_
    change a ∈ (ProbComp.eval (ProbComp.unifFin m >>= cont)).support
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    exact ⟨u, by simp [ProbComp.eval_unifFin], ha⟩

private theorem fsig_step_pure_query {C : Finset (Fin 2)} {κ b L : ℕ} {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigBackQ}
    {s s' : (corruptRouter C (fsig.toProtocol κ C)).State} {sO : State}
    {r : execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) q}
    {cont : execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) q →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hrun : ((corruptRouter C (fsig.toProtocol κ C)).handle q).run s = pure (r, s'))
    (hlen : ((WordInterface.exec sigPartyPort sigIdealNetPort).reply q r).length ≤ L)
    (hnext : RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b L oracle (cont r) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b L oracle
      (ProbOracleComp.query q >>= cont) s sO :=
  .query
    (fun x hx => by
      rw [hrun] at hx
      change x ∈ (ProbOracleComp.runWith oracle (pure (r, s')) sO).support at hx
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
      obtain rfl := hx
      exact hlen)
    (fun x hx => by
      rw [hrun] at hx
      change x ∈ (ProbOracleComp.runWith oracle (pure (r, s')) sO).support at hx
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
      obtain rfl := hx
      exact hnext)

private theorem fsig_sigSim_tickKeyGen_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {keys : List Bool × List Bool} (hpk : keys.1.length ≤ L_pk)
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s)
    (sO : State)
    {cont : RoutedNetR SigOutput Unit × (List Bool × List Bool) →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hcont : ∀ s' : (corruptRouter C (fsig.toProtocol κ C)).State,
      SigStateBounded L_msg L_pk L_sig s' →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (cont (.inr (), keys)) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle (Machine.liftRightProgram (partySpec 2 SigInput SigOutput)
        (((sigSim S κ C).handle (.inr .tickKeyGen)).run keys) >>= cont) s sO := by
  let L := max L_pk (max L_sig L_msg) + 6
  simp only [sigSim, StateT.run, Machine.liftRightProgram_bind, Machine.liftRightProgram_pure,
    Machine.liftRightProgram_query, queryNet, bind_assoc, pure_bind]
  refine fsig_step_pure_query (q := Sum.inr (.inr (.deliverKeyGen keys.1)))
    (r := Sum.inr .ack) (s' := (fsigOnBackdoor (.deliverKeyGen keys.1) s).2) rfl
    (by simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      length_sigIdealNetPort_reply_inr]; change 3 + 1 ≤ L; omega) (hcont _ ?_)
  rcases fsigOnBackdoor_deliverKeyGen keys.1 s with h | ⟨-, -, h⟩ <;> rw [h]
  · exact hs
  · exact ⟨fun pk' h' => (Option.some.inj h') ▸ hpk, hs.pendingSign, hs.sigOut, hs.pendingVerify⟩

private theorem fsig_sigSim_tickSign_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {keys : List Bool × List Bool}
    (hsign : ∀ msg sig, msg.length ≤ L_msg → sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
      sig.length ≤ L_sig)
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s)
    (sO : State)
    {cont : RoutedNetR SigOutput Unit × (List Bool × List Bool) →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hcont : ∀ s' : (corruptRouter C (fsig.toProtocol κ C)).State,
      SigStateBounded L_msg L_pk L_sig s' →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (cont (.inr (), keys)) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle (Machine.liftRightProgram (partySpec 2 SigInput SigOutput)
        (((sigSim S κ C).handle (.inr .tickSign)).run keys) >>= cont) s sO := by
  let L := max L_pk (max L_sig L_msg) + 6
  simp only [sigSim, StateT.run, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    queryNet, bind_assoc]
  refine fsig_step_pure_query (q := Sum.inr (.inr .pollSign))
    (r := Sum.inr (.signPending s.pendingSign)) (s' := s) rfl ?_ ?_
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      length_sigIdealNetPort_reply_inr]
    cases hp : s.pendingSign with
    | none => change 2 + 1 ≤ L; omega
    | some msg =>
      have hm := hs.pendingSign msg hp
      change msg.length + 1 + 2 + 1 ≤ L
      omega
  · cases hp : s.pendingSign with
    | none => simpa only [Machine.liftRightProgram_pure, pure_bind] using hcont s hs
    | some msg =>
      have hm := hs.pendingSign msg hp
      simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
        Machine.liftRightProgram_query, Machine.liftRightProgram_pure, bind_assoc, pure_bind]
      refine repliesFitOn_bind_sample_of_support fun sig hsig => ?_
      have hlen := hsign msg sig hm hsig
      refine fsig_step_pure_query (q := Sum.inr (.inr (.deliverSign sig)))
        (r := Sum.inr .ack) (s' := (fsigOnBackdoor (.deliverSign sig) s).2) rfl
        (by simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
          length_sigIdealNetPort_reply_inr]; change 3 + 1 ≤ L; omega) (hcont _ ?_)
      rcases fsigOnBackdoor_deliverSign sig s with h | ⟨_, -, -, h⟩ <;> rw [h]
      · exact hs
      · exact ⟨hs.vk, (fun _ h' => by cases h'),
          fun s' h' => (Option.some.inj h') ▸ hlen, hs.pendingVerify⟩

private theorem fsig_sigSim_tickVerify_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {keys : List Bool × List Bool}
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s)
    (sO : State)
    {cont : RoutedNetR SigOutput Unit × (List Bool × List Bool) →
      ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
        (RoutedNetR SigOutput SigBackR)) α}
    (hcont : ∀ s' : (corruptRouter C (fsig.toProtocol κ C)).State,
      SigStateBounded L_msg L_pk L_sig s' →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (cont (.inr (), keys)) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle (Machine.liftRightProgram (partySpec 2 SigInput SigOutput)
        (((sigSim S κ C).handle (.inr .tickVerify)).run keys) >>= cont) s sO := by
  let L := max L_pk (max L_sig L_msg) + 6
  simp only [sigSim, StateT.run, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    queryNet, bind_assoc]
  refine fsig_step_pure_query (q := Sum.inr (.inr .pollVerify))
    (r := Sum.inr (.verifyPending s.pendingVerify)) (s' := s) rfl ?_ ?_
  · simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
      length_sigIdealNetPort_reply_inr]
    cases hp : s.pendingVerify with
    | none => change 3 + 1 ≤ L; omega
    | some t =>
      obtain ⟨pk', m', sg'⟩ := t
      have hm := hs.pendingVerify pk' m' sg' hp
      change (encSigVerifyTriple (pk', m', sg')).length + 1 + 3 + 1 ≤ L
      omega
  · cases hp : s.pendingVerify with
    | none => simpa only [Machine.liftRightProgram_pure, pure_bind] using hcont s hs
    | some t =>
      obtain ⟨pk', m', sg'⟩ := t
      simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
        Machine.liftRightProgram_pure, bind_assoc, pure_bind]
      refine fsig_step_pure_query (q := Sum.inr (.inr (.deliverVerify (S.verify pk' m' sg'))))
        (r := Sum.inr .ack)
        (s' := (fsigOnBackdoor (.deliverVerify (S.verify pk' m' sg')) s).2) rfl
        (by simp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
          length_sigIdealNetPort_reply_inr]; change 3 + 1 ≤ L; omega) (hcont _ ?_)
      rcases fsigOnBackdoor_deliverVerify (S.verify pk' m' sg') s with ⟨-, h⟩ | ⟨_, _, _, -, h⟩ <;>
        rw [h]
      · exact hs
      · exact ⟨hs.vk, hs.pendingSign, hs.sigOut, (fun _ _ _ h' => by cases h')⟩

private theorem fsig_sigSim_party_fit {C : Finset (Fin 2)} {κ b L_msg L_pk L_sig : ℕ}
    {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {i : Fin 2} {x : SigInput} (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s)
    (sO : State)
    {cont : Option SigOutput → ProbOracleComp (execSpec 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)) α}
    (hcont : ∀ (r : Option SigOutput) (s' : (corruptRouter C (fsig.toProtocol κ C)).State),
      SigStateBounded L_msg L_pk L_sig s' →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (cont r) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle (ProbOracleComp.query (Sum.inl (i, x)) >>= cont) s sO := by
  by_cases hi : i ∈ C
  · refine fsig_step_pure_query (q := Sum.inl (i, x)) (r := none) (s' := s)
      (by rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl)
      (by simp [WordInterface.exec, WordInterface.sum, WordInterface.net, uc_sig_simps])
      (hcont none s hs)
  · obtain ⟨hlen, hpS, hSO⟩ := sigSlots_onInput_bounded hq hs.vk hs.pendingSign hs.sigOut
    have hpV := sigSlots_onInput_pendingVerify_bounded (vk := s.vk) hq hs.pendingVerify
    refine fsig_step_pure_query (q := Sum.inl (i, x)) (r := (fsigOnInput i x s).1)
      (s' := (fsigOnInput i x s).2)
      (by rw [corruptRouter_handle_inl_of_notMem C _ hi]; rfl) (by
        change (sigPartyPort.reply (s.toSigSlots.onInput s.vk i x).1).length ≤ _; omega)
      (hcont _ _ ⟨hs.vk, hpS, hSO, hpV⟩)

private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) : (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

private theorem fsig_sigSim_corruptParty_fit {C : Finset (Fin 2)} {κ b L_msg L_pk L_sig : ℕ}
    {State α : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {i : Fin 2} {x : SigInput} (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s)
    (sO : State)
    {cont : RoutedNetR SigOutput SigBackR → ProbOracleComp (execSpec 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)) α}
    (hcont : ∀ (r : RoutedNetR SigOutput SigBackR)
      (s' : (corruptRouter C (fsig.toProtocol κ C)).State),
      SigStateBounded L_msg L_pk L_sig s' →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (cont r) s' sO) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle (ProbOracleComp.query (Sum.inr (Sum.inl (i, x))) >>= cont) s sO := by
  by_cases hi : i ∈ C
  · obtain ⟨hlen, hpS, hSO⟩ := sigSlots_onInput_bounded hq hs.vk hs.pendingSign hs.sigOut
    have hpV := sigSlots_onInput_pendingVerify_bounded (vk := s.vk) hq hs.pendingVerify
    refine fsig_step_pure_query (q := Sum.inr (Sum.inl (i, x)))
      (r := Sum.inl (fsigOnInput i x s).1) (s' := (fsigOnInput i x s).2)
      (by uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, IdealFunctionality.toProtocol,
        fsig, StateT.run, stateT_map_apply])
      (by change (sigPartyPort.reply (s.toSigSlots.onInput s.vk i x).1).length + 1 ≤ _; omega)
      (hcont _ _ ⟨hs.vk, hpS, hSO, hpV⟩)
  · refine fsig_step_pure_query (q := Sum.inr (Sum.inl (i, x))) (r := Sum.inl none) (s' := s)
      (by uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, StateT.run])
      (by change 1 ≤ _; omega) (hcont _ s hs)

private theorem fsig_sigSim_runFrom_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α β : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {keys : (liftAdversary (sigSim S κ C)).State} (hpk : keys.1.length ≤ L_pk)
    (hsign : ∀ msg sig, msg.length ≤ L_msg → sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
      sig.length ≤ L_sig)
    {prog : ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) α} {k : ℕ} (hk : k ≤ L_msg)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec sigPartyPort sigRealNetPort).requestCost
      prog k)
    (sO : State)
    {post : α × (liftAdversary (sigSim S κ C)).State → ProbOracleComp (execSpec 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)) β}
    (hpost : ∀ (y : α × (liftAdversary (sigSim S κ C)).State)
      (s : (corruptRouter C (fsig.toProtocol κ C)).State),
      SigStateBounded L_msg L_pk L_sig s →
      RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
        oracle (post y) s sO)
    {s : (corruptRouter C (fsig.toProtocol κ C)).State} (hs : SigStateBounded L_msg L_pk L_sig s) :
    RepliesFitOn (corruptRouter C (fsig.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigIdealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle ((liftAdversary (sigSim S κ C)).runFrom prog keys >>= post) s sO := by
  induction hprog generalizing s with
  | pure a _ =>
    change RepliesFitOn _ _ _ _ _ _ ((liftAdversary (sigSim S κ C)).runFrom (pure a) keys >>= post)
      s sO
    rw [Machine.runFrom_pure, pure_bind]
    exact hpost (a, keys) s hs
  | liftBind op cont m _ ih =>
    rcases op with coin | (⟨i, x⟩ | (⟨i, x⟩ | t))
    · have hm : m ≤ L_msg := by
        simpa only [WordInterface.requestCost, Sum.elim_inl, Nat.add_zero] using hk
      change RepliesFitOn _ _ _ _ _ _ ((liftAdversary (sigSim S κ C)).runFrom
        (ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc]
      exact .coin fun u => ih u hm hs
    · have ⟨hq, hm⟩ : (sigPartyPort.query (i, x)).length ≤ L_msg ∧ m ≤ L_msg := by
        change m + ((sigPartyPort.query (i, x)).length + 1) ≤ L_msg at hk; omega
      change RepliesFitOn _ _ _ _ _ _ ((liftAdversary (sigSim S κ C)).runFrom
        (ProbOracleComp.query (.inl (i, x)) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc]
      simp only [liftAdversary, Machine.liftRight, StateT.run]
      exact fsig_sigSim_party_fit hq hs sO fun r _ hs' => ih r hm hs'
    · have ⟨hq, hm⟩ : (sigPartyPort.query (i, x)).length ≤ L_msg ∧ m ≤ L_msg := by
        change m + (((sigPartyPort.query (i, x)).length + 1) + 1) ≤ L_msg at hk; omega
      change RepliesFitOn _ _ _ _ _ _ ((liftAdversary (sigSim S κ C)).runFrom
        (ProbOracleComp.query (.inr (.inl (i, x))) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc]
      simp only [liftAdversary, Machine.liftRight, sigSim, StateT.run,
        Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
        Machine.liftRightProgram_pure, queryNet, bind_assoc, pure_bind]
      exact fsig_sigSim_corruptParty_fit hq hs sO fun r _ hs' =>
        ih (match r with | .inl out => .inl out | .inr _ => .inl none) hm hs'
    · have hm : m ≤ L_msg := by
        change m + ((sigRealNetPort.query (.inr t)).length + 1) ≤ L_msg at hk; omega
      change RepliesFitOn _ _ _ _ _ _ ((liftAdversary (sigSim S κ C)).runFrom
        (ProbOracleComp.query (.inr (.inr t)) >>= cont) keys >>= post) s sO
      rw [Machine.runFrom_bind, Machine.runFrom_query, bind_assoc]
      have hsimp : ((liftAdversary (sigSim S κ C)).handle (.inr (.inr t))).run keys =
          Machine.liftRightProgram (partySpec 2 SigInput SigOutput)
            (((sigSim S κ C).handle (.inr t)).run (keys : List Bool × List Bool)) := rfl
      rw [hsimp]
      cases t with
      | tickKeyGen =>
        exact fsig_sigSim_tickKeyGen_fit S (keys := keys) hpk hs sO
          (cont := fun p => (liftAdversary (sigSim S κ C)).runFrom (cont p.1) p.2 >>= post)
          fun _ hs' => ih (.inr ()) hm hs'
      | tickSign =>
        exact fsig_sigSim_tickSign_fit S (keys := keys) hsign hs sO
          (cont := fun p => (liftAdversary (sigSim S κ C)).runFrom (cont p.1) p.2 >>= post)
          fun _ hs' => ih (.inr ()) hm hs'
      | tickVerify =>
        exact fsig_sigSim_tickVerify_fit S (keys := keys) hs sO
          (cont := fun p => (liftAdversary (sigSim S κ C)).runFrom (cont p.1) p.2 >>= post)
          fun _ hs' => ih (.inr ()) hm hs'

/-- `fsig.toProtocol` satisfies `Computational.ProtocolCap` against `sigSim S` whenever the
environment has a uniform polynomial-time unary `WordInterface.requestCost` bound, for every
`S : WordSignatureScheme` (no `EUFCMA` assumption). -/
private theorem protocolCap_fsig_sigSim_of_cost (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hCost : HasPolyRequestCost sigPartyPort sigRealNetPort Z) :
    Computational.ProtocolCap sigPartyPort sigBackPort fsig.toProtocol (sigSim S) C Z := by
  obtain ⟨keyBound, sigBound, hkeyPT, hsigPT, hsigMono, hKS⟩ := exists_key_sign_bounds S
  obtain ⟨B, hB, hZ⟩ := hCost
  refine ⟨fun e => max (keyBound e.secParam)
      (max (sigBound e.secParam (B (e.secParam, e.aux))) (B (e.secParam, e.aux))) + 6,
    by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs0
  dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight, sigSim]
  refine repliesFitOn_bind_sample_of_support fun keys hkeys => ?_
  obtain ⟨hpk, hsign⟩ := hKS e.secParam keys hkeys
  rw [map_eq_bind_pure_comp]
  exact fsig_sigSim_runFrom_fit S (keys := keys) hpk
    (fun msg sig hm hsig => (hsign msg sig hsig).trans (hsigMono _ _ _ hm))
    le_rfl (hZ e.secParam e.aux) sO
    (fun y (s : (corruptRouter C (fsig.toProtocol e.secParam C)).State) _ => .pure y.1 s sO)
    ⟨(fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, `sigSim S` carries full
`Computational.ExecCap` against `fsig.toProtocol` for every `S : WordSignatureScheme` (`#10521`). -/
theorem execCap_fsig_sigSim_of_cost (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort sigRealNetPort).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigBackPort sigRealNetPort fsig.toProtocol (sigSim S) C Z :=
  ⟨Computational.ReplyCap.of_global Z C
      ((sigSim_isReplyBounded S).liftRight (iL := WordInterface.net sigPartyPort)),
    protocolCap_fsig_sigSim_of_cost S C Z hCost⟩

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and an environment of
polynomially bounded `WordInterface.requestCost`, `compSim (sigSim S) A` carries full
`Computational.ExecCap` against `fsig.toProtocol` for every `S : WordSignatureScheme` (`#10521`). -/
theorem execCap_fsig_compSim_sigSim_of_cost (S : WordSignatureScheme) {Q R : Type}
    {ctl : WordPort Q R} {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : A.IsPPT sigRealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded sigRealNetPort ctl A) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigBackPort ctl fsig.toProtocol
      (compSim (sigSim S) A) C Z := by
  refine ⟨((compSim_sigSim_isPPT S hA).liftAdversary (party := sigPartyPort)).replyCapOn_of_cost
      C Z hCost, ?_⟩
  change Computational.ReplyCap _ _ _ _ _ (absorbAdversary C (compSim (sigSim S) A) Z)
  rw [absorbAdversary_compSim]
  exact protocolCap_fsig_sigSim_of_cost S C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary sigPartyPort sigRealNetPort ctl hAcost C Z hCost)

/-! ### 4. Real-side `ExecCap` for `sigProtocol S` and signature-cut protocol -/

/-- Private resource identical to `sigResource S κ`, with signatures truncated to `cut` bits. -/
private def sigResourceCut (S : WordSignatureScheme) (cut κ : ℕ) :
    Machine OracleSpec.empty sigResSpec where
  State := (List Bool × List Bool) × Bool
  init := do
    let keys ← S.keyGen κ
    return (keys, false)
  handle
    | .getKey => fun ((pk, sk), reg) => pure (if reg then some pk else none, ((pk, sk), reg))
    | .register => fun (keys, reg) => pure (!reg, (keys, true))
    | .sign msg => fun ((pk, sk), reg) =>
      if reg then do
        let sig ← ProbOracleComp.sample (List.take cut <$> S.sign sk msg)
        return (some sig, ((pk, sk), reg))
      else pure (none, ((pk, sk), reg))
    | .verify pk msg sig => fun st => pure (S.verify pk msg sig, st)

/-- Signature protocol whose internal signing resource truncates signatures to `cut` bits. -/
private def sigProtocolCut (S : WordSignatureScheme) (cut : ℕ) :
    Protocol 2 SigInput SigOutput SigNetQ Unit :=
  sigHybrid.close fun κ _ => sigResourceCut S cut κ

/-- Reachable field-length invariant on `(sigProtocol S κ C).State` (and `sigProtocolCut`). -/
private structure SigProtStateBounded (S : WordSignatureScheme) (L_msg L_pk L_sig : ℕ)
    (st : SigSlots × (List Bool × List Bool) × Bool) : Prop where
  pk : st.2.1.1.length ≤ L_pk
  sign : ∀ msg sig, msg.length ≤ L_msg → sig ∈ (ProbComp.eval (S.sign st.2.1.2 msg)).support →
    sig.length ≤ L_sig
  pendingSign : ∀ msg, st.1.pendingSign = some msg → msg.length ≤ L_msg
  sigOut : ∀ sig, st.1.sigOut = some sig → sig.length ≤ L_sig

private theorem sigProtocol_init_mem (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {s0 : (corruptRouter C (sigProtocol S κ C)).State}
    (hs0 : s0 ∈ (corruptRouter C (sigProtocol S κ C)).init.eval.support) :
    s0.1 = {} ∧ s0.2.1 ∈ (ProbComp.eval (S.keyGen κ)).support := by
  simp only [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
    Machine.comp, sigHybrid, sigResource, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind] at hs0
  obtain ⟨keys, hkeys, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs0
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
  exact ⟨rfl, hkeys⟩

private theorem sigProtocol_handle_party_bounded (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} (i : Fin 2) (x : SigInput)
    {st : (corruptRouter C (sigProtocol S κ C)).State}
    (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    (hst : SigProtStateBounded S L_msg L_pk L_sig st)
    {y : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) (.inl (i, x)) ×
      (corruptRouter C (sigProtocol S κ C)).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (sigProtocol S κ C)).handle (.inl (i, x))).run st))) :
    (sigPartyPort.reply y.1).length ≤ max L_pk (max L_sig L_msg) + 6 ∧
      SigProtStateBounded S L_msg L_pk L_sig y.2 := by
  obtain ⟨slots, ⟨pk, sk⟩, reg⟩ := st
  have hvk : ∀ p, (if reg then some pk else none) = some p → p.length ≤ L_pk := by
    intro p hp; cases reg <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      Option.some.injEq] at hp; exact hp ▸ hst.pk
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem C _ hi] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨by simp [uc_sig_simps], hst⟩
  · have hrun : ((corruptRouter C (sigProtocol S κ C)).handle (.inl (i, x))).run
        (slots, (pk, sk), reg) =
        pure ((slots.onInput (if reg then some pk else none) i x).1,
          ((slots.onInput (if reg then some pk else none) i x).2, (pk, sk), reg)) := by
      uc_norm [corruptRouter, hi, ↓reduceIte, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResource, StateT.run]
    rw [hrun] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    obtain ⟨hlen, hpS, hSO⟩ := sigSlots_onInput_bounded (L_msg := L_msg) hq hvk
      hst.pendingSign hst.sigOut
    exact ⟨by dsimp only at hlen ⊢; omega, ⟨hst.pk, hst.sign, hpS, hSO⟩⟩

private theorem sigProtocol_handle_corruptParty_bounded (S : WordSignatureScheme)
    {C : Finset (Fin 2)} {κ b L_msg L_pk L_sig : ℕ} (i : Fin 2) (x : SigInput)
    {st : (corruptRouter C (sigProtocol S κ C)).State}
    (hq : (sigPartyPort.query (i, x)).length ≤ L_msg)
    (hst : SigProtStateBounded S L_msg L_pk L_sig st)
    {y : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) (.inr (.inl (i, x))) ×
      (corruptRouter C (sigProtocol S κ C)).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inl (i, x)))).run st))) :
    (sigRealNetPort.reply y.1).length ≤ max L_pk (max L_sig L_msg) + 6 ∧
      SigProtStateBounded S L_msg L_pk L_sig y.2 := by
  obtain ⟨slots, ⟨pk, sk⟩, reg⟩ := st
  have hvk : ∀ p, (if reg then some pk else none) = some p → p.length ≤ L_pk := by
    intro p hp; cases reg <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      Option.some.injEq] at hp; exact hp ▸ hst.pk
  by_cases hi : i ∈ C
  · have hrun : ((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inl (i, x)))).run
        (slots, (pk, sk), reg) =
        pure (.inl (slots.onInput (if reg then some pk else none) i x).1,
          ((slots.onInput (if reg then some pk else none) i x).2, (pk, sk), reg)) := by
      uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResource, StateT.run,
        stateT_map_apply]
    rw [hrun] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    obtain ⟨hlen, hpS, hSO⟩ := sigSlots_onInput_bounded (L_msg := L_msg) hq hvk
      hst.pendingSign hst.sigOut
    exact ⟨by simp only [uc_sig_simps] at hlen ⊢; omega, ⟨hst.pk, hst.sign, hpS, hSO⟩⟩
  · have hrun : ((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inl (i, x)))).run
        (slots, (pk, sk), reg) = pure (.inl none, (slots, (pk, sk), reg)) := by
      uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, StateT.run]
    rw [hrun] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    exact ⟨by simp only [uc_sig_simps]; omega, hst⟩

private theorem mem_support_lowerWith_pure_eq {α : Type} {b : ℕ}
    {p : ProbOracleComp OracleSpec.empty α} {x y : α} (hrun : p = pure x)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b p)) : y = x :=
  OracleComp.eq_of_mem_supportWith_pure
    ((congrArg (fun m => y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b m))
      hrun).mp hy)

private theorem sigProtocol_tickKeyGen_bounded (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {slots : SigSlots} {pk sk : List Bool} {reg : Bool}
    (hst : SigProtStateBounded S L_msg L_pk L_sig (slots, (pk, sk), reg))
    {y : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) (.inr (.inr .tickKeyGen)) ×
      (corruptRouter C (sigProtocol S κ C)).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inr .tickKeyGen))).run
        (slots, (pk, sk), reg)))) :
    (sigRealNetPort.reply y.1).length ≤ max L_pk (max L_sig L_msg) + 6 ∧
      SigProtStateBounded S L_msg L_pk L_sig y.2 := by
  cases hkg : slots.keyGenPending <;> cases hreg : reg <;> (
    obtain rfl := mem_support_lowerWith_pure_eq (by uc_norm [corruptRouter, routeNet,
      sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp,
      sigHybrid, sigResource, StateT.run, stateT_map_apply, hkg, hreg, ↓reduceIte,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and] : _ = pure (.inr (), (if slots.keyGenPending && !reg then
        { slots with keyGenPending := false } else slots, (pk, sk),
        if slots.keyGenPending then true else reg))) hy
    exact ⟨by simp only [uc_sig_simps]; omega, ⟨hst.pk, hst.sign,
      by dsimp only; split_ifs <;> exact hst.pendingSign,
      by dsimp only; split_ifs <;> exact hst.sigOut⟩⟩)

private theorem sigProtocol_handle_tick_bounded (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} (t : SigNetQ)
    {st : (corruptRouter C (sigProtocol S κ C)).State}
    (hst : SigProtStateBounded S L_msg L_pk L_sig st)
    {y : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) (.inr (.inr t)) ×
      (corruptRouter C (sigProtocol S κ C)).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (sigProtocol S κ C)).handle (.inr (.inr t))).run st))) :
    (sigRealNetPort.reply y.1).length ≤ max L_pk (max L_sig L_msg) + 6 ∧
      SigProtStateBounded S L_msg L_pk L_sig y.2 := by
  obtain ⟨slots, ⟨pk, sk⟩, reg⟩ := st
  have hreply : (sigRealNetPort.reply (Sum.inr () : RoutedNetR SigOutput Unit)).length ≤
      max L_pk (max L_sig L_msg) + 6 := by simp only [uc_sig_simps]; omega
  cases t with
  | tickKeyGen => exact sigProtocol_tickKeyGen_bounded S hst hy
  | tickSign =>
    cases hp : slots.pendingSign with
    | none =>
      obtain rfl := mem_support_lowerWith_pure_eq (by uc_norm [corruptRouter, routeNet,
        sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp,
        sigHybrid, sigResource, StateT.run, stateT_map_apply, hp] :
        _ = pure (.inr (), (slots, (pk, sk), reg))) hy
      exact ⟨hreply, hst⟩
    | some msg =>
      cases reg with
      | false =>
        obtain rfl := mem_support_lowerWith_pure_eq (by uc_norm [corruptRouter, routeNet,
          sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp,
          sigHybrid, sigResource, StateT.run, stateT_map_apply, hp] :
          _ = pure (.inr (), (slots, (pk, sk), false))) hy
        exact ⟨hreply, hst⟩
      | true =>
        let slotsS : SigSlots := slots
        have hy' : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
            ((fun sig => (.inr (), ({ slotsS with pendingSign := none, sigOut := some sig },
              (pk, sk), true))) <$> ProbOracleComp.sample (S.sign sk msg))) :=
          (congrArg (fun m => y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty
            b m)) (by rw [map_eq_bind_pure_comp]; uc_norm [corruptRouter, routeNet, sigProtocol,
              HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, sigHybrid,
              sigResource, StateT.run, stateT_map_apply, hp, ↓reduceIte, Function.comp_def,
              slotsS])).mp hy
        rw [ProbOracleComp.lowerWith_map, ProbOracleComp.lowerWith_sample] at hy'
        supp_cases hy' with ⟨sig, hsig, rfl⟩
        rw [show OracleComp.supportWith (fun _ => Set.univ) (ProbOracleComp.sample (S.sign sk msg))
          = (S.sign sk msg).eval.support from ProbOracleComp.support_sample _] at hsig
        exact ⟨hreply, ⟨hst.pk, hst.sign, (fun _ h => by cases h),
          fun _ h => (Option.some.inj h) ▸ hst.sign msg sig (hst.pendingSign msg hp) hsig⟩⟩
  | tickVerify =>
    cases hp : slots.pendingVerify with
    | none =>
      obtain rfl := mem_support_lowerWith_pure_eq (by uc_norm [corruptRouter, routeNet,
        sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp,
        sigHybrid, sigResource, StateT.run, stateT_map_apply, hp] :
        _ = pure (.inr (), (slots, (pk, sk), reg))) hy
      exact ⟨hreply, hst⟩
    | some tr =>
      obtain rfl := mem_support_lowerWith_pure_eq (by uc_norm [corruptRouter, routeNet,
        sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp,
        sigHybrid, sigResource, StateT.run, stateT_map_apply, hp] : _ = pure (Sum.inr (),
          ({ slots with pendingVerify := none, verifyOut := some (S.verify tr.1 tr.2.1 tr.2.2) },
            (pk, sk), reg))) hy
      exact ⟨hreply, ⟨hst.pk, hst.sign, hst.pendingSign, hst.sigOut⟩⟩

private theorem sigProtocol_handle_bounded (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ}
    {q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ}
    {st : (corruptRouter C (sigProtocol S κ C)).State}
    (hq : ((WordInterface.exec sigPartyPort sigRealNetPort).request q).length ≤ L_msg)
    (hst : SigProtStateBounded S L_msg L_pk L_sig st)
    {y : protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) q × (corruptRouter C (sigProtocol S κ C)).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C (sigProtocol S κ C)).handle q).run st))) :
    ((WordInterface.exec sigPartyPort sigRealNetPort).reply q y.1).length ≤
        max L_pk (max L_sig L_msg) + 6 ∧
      SigProtStateBounded S L_msg L_pk L_sig y.2 := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | t)
  · exact sigProtocol_handle_party_bounded S i x hq hst hy
  · have hq' : (sigPartyPort.query (i, x)).length ≤ L_msg := by
      change (sigPartyPort.query (i, x)).length + 1 ≤ L_msg at hq; omega
    exact sigProtocol_handle_corruptParty_bounded S i x hq' hst hy
  · exact sigProtocol_handle_tick_bounded S t hst hy

private theorem sigProtocol_repliesFitOn_of_cost (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ b L_msg L_pk L_sig : ℕ} {State α : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    {prog : ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) α} {k : ℕ} (hk : k ≤ L_msg)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec sigPartyPort sigRealNetPort).requestCost
      prog k)
    {st : (corruptRouter C (sigProtocol S κ C)).State}
    (hst : SigProtStateBounded S L_msg L_pk L_sig st) (sO : State) :
    RepliesFitOn (corruptRouter C (sigProtocol S κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b (max L_pk (max L_sig L_msg) + 6)
      oracle prog st sO := by
  induction hprog generalizing st sO with
  | pure a _ => exact .pure a st sO
  | liftBind op cont m _ ih =>
    rcases op with coin | q
    · exact .coin fun u => ih u (by simpa only [WordInterface.requestCost, Sum.elim_inl,
        Nat.add_zero] using hk) hst sO
    · have hq : ((WordInterface.exec sigPartyPort sigRealNetPort).request q).length ≤ L_msg := by
        change m + (((WordInterface.exec sigPartyPort sigRealNetPort).request q).length + 1) ≤
          L_msg at hk; omega
      have hm : m ≤ L_msg := by
        change m + (((WordInterface.exec sigPartyPort sigRealNetPort).request q).length + 1) ≤
          L_msg at hk; omega
      refine .query
        (fun x hx => (sigProtocol_handle_bounded S hq hst
          (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 hm (sigProtocol_handle_bounded S hq hst
          (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

private theorem protocolCap_sigProtocol_of_absCost (S : WordSignatureScheme) {Q R : Type}
    {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R} (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hAbs : HasPolyRequestCost sigPartyPort sigRealNetPort (absorbAdversary C A Z)) :
    Computational.ProtocolCap sigPartyPort sigTickPort (sigProtocol S) A C Z := by
  obtain ⟨keyBound, sigBound, hkeyPT, hsigPT, hsigMono, hKS⟩ := exists_key_sign_bounds S
  obtain ⟨B, hB, hZ⟩ := hAbs
  refine ⟨fun e => max (keyBound e.secParam)
      (max (sigBound e.secParam (B (e.secParam, e.aux))) (B (e.secParam, e.aux))) + 6,
    by realize_ppt, fun e _ oracle sO s0 hs0 => ?_⟩
  obtain ⟨h0, hkeys⟩ := sigProtocol_init_mem S e.secParam C hs0
  obtain ⟨hpk, hsign⟩ := hKS e.secParam s0.2.1 hkeys
  exact sigProtocol_repliesFitOn_of_cost S oracle le_rfl (hZ e.secParam e.aux)
    ⟨hpk, fun msg sig hm hsig => (hsign msg sig hsig).trans (hsigMono _ _ _ hm),
      fun _ h => by simp [h0] at h, fun _ h => by simp [h0] at h⟩ sO

/-- For any strict-PPT `AdversaryRequestCostBounded` adversary `A` and an environment of
polynomially bounded `WordInterface.requestCost`, the untruncated real execution of
`sigProtocol S` carries full `Computational.ExecCap` (`#10521`), for every
`S : WordSignatureScheme` (deriving `sigSource`'s `ProtocolCap` with no `EUFCMA` assumption). -/
theorem execCap_sigProtocol_of_cost (S : WordSignatureScheme) {Q R : Type} {ctl : WordPort Q R}
    {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : A.IsPPT sigRealNetPort ctl)
    (hAcost : AdversaryRequestCostBounded sigRealNetPort ctl A) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput Q R)
    (hCost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort ctl).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap sigPartyPort sigTickPort ctl (sigProtocol S) A C Z :=
  ⟨(hA.liftAdversary (party := sigPartyPort)).replyCapOn_of_cost C Z hCost,
    protocolCap_sigProtocol_of_absCost S C Z
      (hasPolyRequestCost_absorbAdversary sigPartyPort sigRealNetPort ctl hAcost C Z hCost)⟩

/-! ### 5. `Profile.execCut` witnesses and emulation -/

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] Theorem 2 / [Canetti2020]; two-party
static-corruption pull-based word-port model with corrupted signer sealed-key caveat `#8377`,
`dummyAdversary` only, and uniform environment `WordInterface.requestCost` bound): for an
EUF-CMA signature scheme `S`, `sigSim S` simulates `dummyAdversary` against `sigProtocol S` and
carries full ideal-side `Computational.ExecCap` into `sigExecCutTarget`. -/
theorem sig_execCut_dummy_witness (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Computational.Witness sigPartyPort sigRealNetPort
      (sigExecCutSource sigRealNetPort) (sigExecCutTarget sigRealNetPort)
      (sigProtocol S) fsig.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)) (sigSim S) :=
  (sig_dummy_witness S hS).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_sigProtocol_of_cost S
      sigExecCutSource_eligible_dummy.1 sigExecCutSource_eligible_dummy.2 C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1, execCap_fsig_sigSim_of_cost S C Z hZ.2⟩)

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] Theorem 2 / [Canetti2020]; two-party
static-corruption pull-based word-port model with corrupted signer sealed-key caveat `#8377`,
`AdversaryRequestCostBounded` `#5293`, and uniform environment `WordInterface.requestCost` bound):
for an EUF-CMA signature scheme `S` and any `sigExecCutSource`-eligible adversary `A`,
`compSim (sigSim S) A` simulates `A` against `sigProtocol S` and carries full ideal-side
`Computational.ExecCap` into `sigExecCutTarget`. -/
theorem sig_execCut_witness (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) :
    Computational.Witness sigPartyPort ctl
      (sigExecCutSource ctl) (sigExecCutTarget ctl)
      (sigProtocol S) fsig.toProtocol A (compSim (sigSim S) A) :=
  (sig_witness S hS ctl A ⟨hA.1, trivial⟩).mono id
    (fun C Z hZ => ⟨hZ.1, execCap_sigProtocol_of_cost S hA.1 hA.2 C Z hZ.2⟩)
    (fun C Z hZ _ => ⟨hZ.1, execCap_fsig_compSim_sigSim_of_cost S hA.1 hA.2 C Z hZ.2⟩)

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] Theorem 2 / [Canetti2020]; two-party
static-corruption pull-based word-port model with corrupted signer sealed-key caveat `#8377`,
`AdversaryRequestCostBounded` `#5293`, and uniform environment `WordInterface.requestCost` bound):
for an EUF-CMA signature scheme `S`, `sigProtocol S` emulates `fsig.toProtocol` from the
scheme-independent profile `sigExecCutSource ctl` into the `Profile.execCut`-hardened target
`sigExecCutTarget ctl` at every control port `ctl`. -/
theorem sig_emulatesOn_execCut (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type}
    (ctl : WordPort Q R) :
    Computational.EmulatesOn sigPartyPort ctl
      (sigExecCutSource ctl) (sigExecCutTarget ctl)
      (sigProtocol S) fsig.toProtocol :=
  fun _ hA => ⟨_, sig_execCut_witness S hS ctl hA⟩

/-! ### 6. Closed uniform strict-PPT output laws for untruncated executions -/

/-- Under `sigExecCutSource ctl`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law (`ProbComp.eval`) of the untruncated ideal execution of `fsig.toProtocol` with
`compSim (sigSim S) A`, for every `S : WordSignatureScheme` (no `EUFCMA` assumption; `#10521`,
`#5293`, `#8377`). -/
theorem isPPT_ideal_exec_sig_execCut (S : WordSignatureScheme) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput Q R}
    (hZ : (sigExecCutSource ctl).Tests sigPartyPort ctl A C Z) :
    IsPPT encBool (fun κ z => exec fsig.toProtocol (compSim (sigSim S) A) C Z κ z) :=
  have hcaps := execCap_fsig_compSim_sigSim_of_cost S hA.1 hA.2 C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex sigIOPort) fsig_isPPT.toProtocol
    (compSim_sigSim_isPPT S hA.1) hZ.1 C hcaps.1 hcaps.2

/-- Structured view of `(sigProtocol S κ C).State` for binary state encoding. -/
private structure SigProtFull where
  slots : SigSlots
  pk : List Bool
  sk : List Bool
  reg : Bool

private dec_structure encSigProtFull decSigProtFull : SigProtFull where
  slots : sigSlotsDecoder,
  pk : Decoder.bits,
  sk : Decoder.bits,
  reg : Decoder.bool

private def sigProtEquiv : SigSlots × (List Bool × List Bool) × Bool ≃ SigProtFull where
  toFun st := ⟨st.1, st.2.1.1, st.2.1.2, st.2.2⟩
  invFun s := (s.slots, (s.pk, s.sk), s.reg)
  left_inv _ := rfl
  right_inv _ := rfl

private def sigProtCodec : WordCodec (SigSlots × (List Bool × List Bool) × Bool) :=
  .ofDecoder (decSigProtFull.mapEquiv sigProtEquiv)

private theorem length_sigProtCodec (st : SigSlots × (List Bool × List Bool) × Bool) :
    (sigProtCodec.enc st).length =
      4 * (encSilentOption encBits st.1.pendingSign).length +
      4 * (encSilentOption encBits st.1.sigOut).length +
      4 * (encSilentOption encSigVerifyTriple st.1.pendingVerify).length +
      2 * (encSilentOption encBool st.1.verifyOut).length +
      2 * st.2.1.1.length + 2 * st.2.1.2.length + 16 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, ⟨pk, sk⟩, reg⟩ := st
  have hreg : (encBool reg).length = 1 := by cases reg <;> rfl
  change (encSigProtFull ⟨⟨kp, ps, so, pv, vo⟩, pk, sk, reg⟩).length = _
  enc_len [encSigProtFull_apply, encSigProtFullFields, encSigSlots_apply, encSigSlotsFields,
    encSigVerifyTriple, hreg]

private def sigProtOnParty (C : Finset (Fin 2)) (forCorrupt : Bool) (q : Fin 2 × SigInput)
    (st : SigProtFull) : Option SigOutput × SigProtFull :=
  if decide (q.1 ∈ C) == forCorrupt then
    let r := st.slots.onInput (if st.reg then some st.pk else none) q.1 q.2
    (r.1, { st with slots := r.2 })
  else (none, st)

private def sigProtCutTick (S : WordSignatureScheme) (cut : ℕ) (t : SigNetQ) (st : SigProtFull) :
    ProbComp SigProtFull :=
  match t with
  | .tickKeyGen =>
    if st.slots.keyGenPending then
      pure { st with
        slots := if !st.reg then { st.slots with keyGenPending := false } else st.slots
        reg := true }
    else pure st
  | .tickSign =>
    match st.slots.pendingSign with
    | some msg =>
      if st.reg then
        (fun sig => { st with
          slots := { st.slots with
            pendingSign := none
            sigOut := some (List.take cut sig) } }) <$> S.sign st.sk msg
      else pure st
    | none => pure st
  | .tickVerify =>
    match st.slots.pendingVerify with
    | some (pk', msg, sig) =>
      pure { st with
        slots := { st.slots with
          pendingVerify := none
          verifyOut := some (S.verify pk' msg sig) } }
    | none => pure st

private theorem sigProtCut_handle_word (S : WordSignatureScheme) (C : Finset (Fin 2))
    (e : EnvParam)
    (req : (WordInterface.exec sigPartyPort sigRealNetPort).Channel × List Bool)
    (w : List Bool) :
    wordHandle (fun κ C => corruptRouter C (sigProtocolCut S e.replyBound κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) (fun _ _ => sigProtCodec)
        ⟨e.secParam, e.replyBound, C⟩ req w =
      let st := sigProtEquiv (sigProtCodec.decode w)
      match req.1 with
      | .inl () =>
        let r := sigProtOnParty C false (sigPartyPort.queryDecoder.decode req.2) st
        pure (sigPartyPort.reply r.1, encSigProtFull r.2)
      | .inr () =>
        match sigRealNetPort.queryDecoder.decode req.2 with
        | .inl pq =>
          let r := sigProtOnParty C true pq st
          pure (sigRealNetPort.reply (.inl r.1), encSigProtFull r.2)
        | .inr t =>
          ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
            <$> sigProtCutTick S e.replyBound t st) := by
  obtain ⟨ch, reqW⟩ := req
  rcases hst : sigProtCodec.decode w with ⟨⟨kp, ps, so, pv, vo⟩, ⟨pk, sk⟩, reg⟩
  rcases ch with ⟨⟩ | ⟨⟩
  · dsimp only [wordHandle, WordInterface.exec, WordInterface.sum, WordInterface.net]
    rw [hst]
    rcases sigPartyPort.queryDecoder.decode reqW with ⟨i, x⟩
    by_cases hi : i ∈ C <;>
      uc_norm [corruptRouter, hi, ↓reduceIte, sigProtocolCut, HybridFunctionality.close,
        HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, StateT.run,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, sigProtOnParty, sigProtEquiv]
  · dsimp only [wordHandle, WordInterface.exec, WordInterface.sum, WordInterface.net]
    rw [hst]
    rcases sigRealNetPort.queryDecoder.decode reqW with ⟨i, x⟩ | (_ | _ | _)
    · by_cases hi : i ∈ C <;>
        uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, sigProtocolCut, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, StateT.run,
          stateT_map_apply, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, sigProtOnParty,
          sigProtEquiv]
    · cases kp <;> cases reg <;>
        uc_norm [corruptRouter, routeNet, sigProtocolCut, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, StateT.run,
          stateT_map_apply, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, sigProtCutTick,
          sigProtEquiv]
    · cases ps <;> cases reg <;>
        uc_norm [corruptRouter, routeNet, sigProtocolCut, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, StateT.run,
          stateT_map_apply, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
          ProbOracleComp.simulate_map, ProbOracleComp.sample_map, ProbOracleComp.sample_bind,
          ProbOracleComp.sample_pure, sigProtCutTick, sigProtEquiv, Equiv.coe_fn_mk,
          Functor.map_map, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def]
    · rcases pv with _ | ⟨pk', m', sg'⟩ <;>
        uc_norm [corruptRouter, routeNet, sigProtocolCut, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, StateT.run,
          stateT_map_apply, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, sigProtCutTick,
          sigProtEquiv]

private theorem sigProtCutTick_ppt (S : WordSignatureScheme) :
    IsOraclePPTOn (Operation := WordInterface.empty.Channel)
      (encProd (encProd encUnary encSigProtFull) sigTickPort.query)
      (encProd encBits encBits)
      (fun p : (ℕ × SigProtFull) × SigNetQ =>
        ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
          <$> sigProtCutTick S p.1.1 p.2 p.1.2)) := by
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have : Finite SigNetQ := Finite.of_equiv _ sigNetQEquiv.symm
  refine IsOraclePPTOn.finite_cases (Operation := WordInterface.empty.Channel)
    (tagEncoding := sigTickPort.query)
    (branch := fun t (p : (ℕ × SigProtFull) × SigNetQ) =>
      ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
        <$> sigProtCutTick S p.1.1 t p.1.2))
    (.snd _ _) fun t => ?_
  cases t with
  | tickKeyGen => realize_ppt [sigProtCutTick, sigRealNetPort, WordPort.sum]
  | tickSign =>
    have hbody : IsPPTOn (encProd (encProd encUnary encSigProtFull) sigTickPort.query)
        (encProd encBits encBits) (fun p =>
          (fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st')) <$>
            if p.1.2.slots.pendingSign.isSome && p.1.2.reg then
              (fun sig => { p.1.2 with
                slots := { p.1.2.slots with
                  pendingSign := none
                  sigOut := some (List.take p.1.1 sig) } }) <$>
                S.sign p.1.2.sk (p.1.2.slots.pendingSign.getD [])
            else pure p.1.2) := by realize_ppt [sigRealNetPort, WordPort.sum]
    exact (hbody.congr fun ⟨⟨cut, st⟩, _⟩ => by
      cases hps : st.slots.pendingSign <;> cases hreg : st.reg <;>
        simp [sigProtCutTick, hps, hreg]).isOraclePPTOn
  | tickVerify =>
    have hbody : ComputableInPolyTime
        (fun p : (ℕ × SigProtFull) × SigNetQ =>
          let st' := if p.1.2.slots.pendingVerify.isSome then
            let t := p.1.2.slots.pendingVerify.getD ([], [], [])
            { p.1.2 with
              slots := { p.1.2.slots with
                pendingVerify := none
                verifyOut := some (S.verify t.1 t.2.1 t.2.2) } }
          else p.1.2
          (sigRealNetPort.reply (.inr ()), encSigProtFull st'))
        (encProd (encProd encUnary encSigProtFull) sigTickPort.query)
        (encProd encBits encBits) := by realize_ppt [sigRealNetPort, WordPort.sum]
    exact (hbody.isPPTOn.congr fun ⟨⟨cut, st⟩, _⟩ => by
      cases hpv : st.slots.pendingVerify <;> simp [sigProtCutTick, hpv]).isOraclePPTOn

private theorem sigProtCut_handler_ppt (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    let iE := WordInterface.exec sigPartyPort sigRealNetPort
    IsOraclePPTOn (Operation := WordInterface.empty.Channel)
      (encHandlerCall encEnvParam (encFinite iE.Channel) encBits) (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => corruptRouter C (sigProtocolCut S x.1.replyBound κ C))
        WordInterface.empty iE (fun _ _ => sigProtCodec) ⟨x.1.secParam, x.1.replyBound, C⟩
        x.2.1 x.2.2) := by
  intro iE
  let EArg := encHandlerCall encEnvParam (encFinite iE.Channel) encBits
  have _ := computable_sigSlots_onSigner
  have _ := computable_sigSlots_onVerifier
  have _ := sigPartyPort.queryDecoder.computableInPolyTime
  have _ := sigRealNetPort.queryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun i : Fin 2 => decide (i ∈ C)) (encFinEnum (Fin 2)) encBool :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 2)) (tag := id)
      (branch := fun i _ => decide (i ∈ C)) (.id') fun _ => .const _
  have hparty (fc : Bool) : ComputableInPolyTime
      (fun p : (Fin 2 × SigInput) × SigProtFull => sigProtOnParty C fc p.1 p.2)
      (encProd sigPartyPort.query encSigProtFull) (encProd sigPartyPort.reply encSigProtFull) := by
    realize_ppt [sigProtOnParty, SigSlots.onInput, sigPartyPort, WordPort.party]
  have hst : ComputableInPolyTime
      (fun x : EnvParam × (iE.Channel × List Bool) × List Bool =>
        sigProtEquiv (sigProtCodec.decode x.2.2)) EArg encSigProtFull :=
    (decSigProtFull.computableInPolyTime.comp (show ComputableInPolyTime (fun x => x.2.2) EArg
      encBits by realize_ppt [EArg, encHandlerCall])).of_enc_eq fun _ => rfl
  refine (IsOraclePPTOn.finite_cases (Operation := WordInterface.empty.Channel)
      (tagEncoding := encFinite iE.Channel)
      (tag := fun x : EnvParam × (iE.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => match ch with
        | .inl () =>
          let r := sigProtOnParty C false (sigPartyPort.queryDecoder.decode x.2.1.2)
            (sigProtEquiv (sigProtCodec.decode x.2.2))
          pure (sigPartyPort.reply r.1, encSigProtFull r.2)
        | .inr () => match sigRealNetPort.queryDecoder.decode x.2.1.2 with
          | .inl pq =>
            let r := sigProtOnParty C true pq (sigProtEquiv (sigProtCodec.decode x.2.2))
            pure (sigRealNetPort.reply (.inl r.1), encSigProtFull r.2)
          | .inr t => ProbOracleComp.sample ((fun st' => (sigRealNetPort.reply (.inr ()),
              encSigProtFull st')) <$>
            sigProtCutTick S x.1.replyBound t (sigProtEquiv (sigProtCodec.decode x.2.2))))
      (by realize_ppt [encHandlerCall]) ?_).of_eq
    fun x => (sigProtCut_handle_word S C x.1 x.2.1 x.2.2).symm
  rintro (⟨⟩ | ⟨⟩)
  · dsimp only; have _ := hparty false
    exact (show ComputableInPolyTime _ EArg _ by
      realize_ppt [EArg, encHandlerCall]).isPPTOn.isOraclePPTOn
  · dsimp only; have _ := hparty true
    refine (IsOraclePPTOn.ite (Operation := WordInterface.empty.Channel)
      (input := EArg) (output := encProd encBits encBits)
      (condition := fun x => (sigRealNetPort.queryDecoder.decode x.2.1.2).isLeft)
      (by realize_ppt [EArg, encHandlerCall, Sum.isLeft])
      ((show ComputableInPolyTime (fun x =>
          let r := sigProtOnParty C true
            ((sigRealNetPort.queryDecoder.decode x.2.1.2).elim id fun _ => (0, .keyGen))
            (sigProtEquiv (sigProtCodec.decode x.2.2))
          (sigRealNetPort.reply (.inl r.1), encSigProtFull r.2)) EArg (encProd encBits encBits) by
        realize_ppt [EArg, encHandlerCall, sigRealNetPort, WordPort.sum]).isPPTOn.isOraclePPTOn)
      ((sigProtCutTick_ppt S).preprocess (show ComputableInPolyTime (fun x =>
          ((x.1.replyBound, sigProtEquiv (sigProtCodec.decode x.2.2)),
            (sigRealNetPort.queryDecoder.decode x.2.1.2).elim (fun _ => .tickKeyGen) id))
        EArg (encProd (encProd encUnary encSigProtFull) sigTickPort.query) by
        realize_ppt [EArg, encHandlerCall, sigRealNetPort, WordPort.sum]))).of_eq fun x => ?_
    cases sigRealNetPort.queryDecoder.decode x.2.1.2 <;> rfl

private theorem sigProtOnParty_growth (C : Finset (Fin 2)) (fc : Bool) (q : Fin 2 × SigInput)
    (st : SigProtFull) :
    (encSigProtFull (sigProtOnParty C fc q st).2).length ≤
      (encSigProtFull st).length + 8 * (sigPartyPort.query q).length + 12 := by
  have h1 := length_sigIOPort_query_le_party q
  have h2 := sigInputWordSize_le_query q.2
  change (sigProtCodec.enc (sigProtEquiv.symm (sigProtOnParty C fc q st).2)).length ≤
    (sigProtCodec.enc (sigProtEquiv.symm st)).length + 8 * (sigPartyPort.query q).length + 12
  dsimp only [sigProtOnParty]
  by_cases h : (decide (q.1 ∈ C) == fc) = true
  · simp only [h, ↓reduceIte]
    let e0 : SigState :=
      { toSigSlots := st.slots, signerCorrupt := false, vk := if st.reg then some st.pk else none }
    have hfsig := length_encSigState_fsigOnInput_le q.1 q.2 e0
    have hl0 := length_encSigState e0
    have hl1 := length_encSigState (fsigOnInput q.1 q.2 e0).2
    rw [length_sigProtCodec, length_sigProtCodec]
    dsimp only [sigProtEquiv, Equiv.coe_fn_symm_mk, fsigOnInput, e0] at hfsig hl0 hl1 ⊢
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem length_encSigProtFull (st : SigProtFull) :
    (encSigProtFull st).length =
      4 * (encSilentOption encBits st.slots.pendingSign).length +
      4 * (encSilentOption encBits st.slots.sigOut).length +
      4 * (encSilentOption encSigVerifyTriple st.slots.pendingVerify).length +
      2 * (encSilentOption encBool st.slots.verifyOut).length +
      2 * st.pk.length + 2 * st.sk.length + 16 :=
  length_sigProtCodec (sigProtEquiv.symm st)

private theorem sigProtCutTick_growth (S : WordSignatureScheme) (cut : ℕ) (t : SigNetQ)
    (st st' : SigProtFull) (hst' : st' ∈ (sigProtCutTick S cut t st).eval.support) :
    (encSigProtFull st').length ≤ (encSigProtFull st).length + 4 * cut + 12 := by
  cases t with
  | tickKeyGen =>
    dsimp only [sigProtCutTick] at hst'
    split_ifs at hst'
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'
      rw [length_encSigProtFull, length_encSigProtFull]; dsimp only; omega
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'
      rw [length_encSigProtFull, length_encSigProtFull]; dsimp only; omega
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'; omega
  | tickSign =>
    dsimp only [sigProtCutTick] at hst'
    cases hps : st.slots.pendingSign with
    | none =>
      rw [hps] at hst'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'
      omega
    | some msg =>
      rw [hps] at hst'
      split_ifs at hst' with hreg
      · rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hst'
        obtain ⟨sig, -, rfl⟩ := hst'
        have htk := List.length_take_le cut sig
        rw [length_encSigProtFull, length_encSigProtFull]
        dsimp only
        have hlen0 : (encOption encBits none).length = 0 := rfl
        have hlen1 : (encOption encBits (some (List.take cut sig))).length =
            (List.take cut sig).length + 1 := rfl
        omega
      · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'
        omega
  | tickVerify =>
    dsimp only [sigProtCutTick] at hst'
    cases hpv : st.slots.pendingVerify with
    | none =>
      rw [hpv] at hst'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'
      omega
    | some tr =>
      obtain ⟨pk', m', sg'⟩ := tr
      rw [hpv] at hst'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hst'
      rw [length_encSigProtFull, length_encSigProtFull]
      dsimp only
      have hlen0 : (encOption encSigVerifyTriple none).length = 0 := rfl
      have hlen1 : (encOption encBool (some (S.verify pk' m' sg'))).length = 2 := by
        cases S.verify pk' m' sg' <;> rfl
      omega

private theorem sigProtCut_preserve (S : WordSignatureScheme) (C : Finset (Fin 2)) (e : EnvParam)
    (req : (WordInterface.exec sigPartyPort sigRealNetPort).Channel × List Bool) (state : List Bool)
    (hstate : state ∈ Set.range sigProtCodec.enc) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (fun κ C => corruptRouter C (sigProtocolCut S e.replyBound κ C)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) (fun _ _ => sigProtCodec)
      ⟨e.secParam, e.replyBound, C⟩ req state)) :
    res.2 ∈ Set.range sigProtCodec.enc ∧
      res.2.length ≤ state.length +
        (8 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode req.2)).length +
          8 * (sigRealNetPort.query (sigRealNetPort.queryDecoder.decode req.2)).length +
          4 * e.replyBound + 12) := by
  obtain ⟨st0, rfl⟩ := hstate
  rcases req with ⟨⟨⟩ | ⟨⟩, reqW⟩
  · rw [sigProtCut_handle_word, sigProtCodec.decode_enc] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    refine ⟨⟨sigProtEquiv.symm _, rfl⟩, ?_⟩
    have := sigProtOnParty_growth C false (sigPartyPort.queryDecoder.decode reqW) (sigProtEquiv st0)
    have hstLen : (encSigProtFull (sigProtEquiv st0)).length = (sigProtCodec.enc st0).length := rfl
    dsimp only at this ⊢; omega
  · rw [sigProtCut_handle_word, sigProtCodec.decode_enc] at hres
    have hstLen : (encSigProtFull (sigProtEquiv st0)).length = (sigProtCodec.enc st0).length := rfl
    rcases hq : sigRealNetPort.queryDecoder.decode reqW with pq | t
    · dsimp only at hres
      rw [hq] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      refine ⟨⟨sigProtEquiv.symm _, rfl⟩, ?_⟩
      have h1 := sigProtOnParty_growth C true pq (sigProtEquiv st0)
      have h2 : (sigPartyPort.query pq).length ≤ (sigRealNetPort.query (.inl pq)).length :=
        Nat.le_succ _
      dsimp only at h1 h2 hstLen ⊢; omega
    · dsimp only at hres
      rw [hq] at hres
      change res ∈ OracleComp.support (ProbOracleComp.sample
        ((fun st' => (sigRealNetPort.reply (.inr ()), encSigProtFull st')) <$>
          sigProtCutTick S e.replyBound t (sigProtEquiv st0))) at hres
      rw [ProbOracleComp.support_sample, ProbComp.eval_map, PMF.mem_support_map_iff] at hres
      obtain ⟨st', hst', rfl⟩ := hres
      refine ⟨⟨sigProtEquiv.symm st', rfl⟩, ?_⟩
      have htk := sigProtCutTick_growth S e.replyBound t (sigProtEquiv st0) st' hst'
      dsimp only at htk ⊢; omega

private theorem closeProgram_sigProtocolCut_handle_eq (S : WordSignatureScheme)
    {C : Finset (Fin 2)} {κ L_msg L_pk L_sig cut : ℕ} (hcut : L_sig ≤ cut)
    (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
    (st : SigSlots × (List Bool × List Bool) × Bool)
    (hst : SigProtStateBounded S L_msg L_pk L_sig st) :
    (Machine.closeProgram
      (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)).eval =
    (Machine.closeProgram
      (((corruptRouter C (sigProtocol S κ C)).handle q).run st)).eval := by
  obtain ⟨slots, ⟨pk, sk⟩, reg⟩ := st
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (_ | _ | _))
  · by_cases hi : i ∈ C <;>
      uc_norm [corruptRouter, hi, ↓reduceIte, sigProtocolCut, sigProtocol,
        HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, sigHybrid,
        sigResourceCut, sigResource, StateT.run]
  · by_cases hi : i ∈ C <;>
      uc_norm [corruptRouter, routeNet, hi, ↓reduceIte, sigProtocolCut, sigProtocol,
        HybridFunctionality.close, HybridFunctionality.toMachine, Machine.comp, sigHybrid,
        sigResourceCut, sigResource, StateT.run, stateT_map_apply]
  · cases hkg : slots.keyGenPending <;> cases reg <;>
      uc_norm [corruptRouter, routeNet, sigProtocolCut, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, sigResource,
        StateT.run, stateT_map_apply, hkg]
  · cases hp : slots.pendingSign with
    | none =>
      uc_norm [corruptRouter, routeNet, sigProtocolCut, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, sigResource,
        StateT.run, stateT_map_apply, hp]
    | some msg =>
      cases reg with
      | false =>
        uc_norm [corruptRouter, routeNet, sigProtocolCut, sigProtocol, HybridFunctionality.close,
          HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, sigResource,
          StateT.run, stateT_map_apply, hp]
      | true =>
        have h1 : (Machine.closeProgram (((corruptRouter C (sigProtocolCut S cut κ C)).handle
            (.inr (.inr .tickSign))).run (slots, (pk, sk), true))).eval =
            (S.sign sk msg).eval.map fun sig => (.inr (),
              ({ slots with pendingSign := none, sigOut := some (List.take cut sig) },
                (pk, sk), true)) := by
          uc_norm [corruptRouter, routeNet, sigProtocolCut, HybridFunctionality.close,
            HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut,
            StateT.run, stateT_map_apply, hp, ↓reduceIte, pmf_norm]
        have h2 : (Machine.closeProgram (((corruptRouter C (sigProtocol S κ C)).handle
            (.inr (.inr .tickSign))).run (slots, (pk, sk), true))).eval =
            (S.sign sk msg).eval.map fun sig => (.inr (),
              ({ slots with pendingSign := none, sigOut := some sig },
                (pk, sk), true)) := by
          uc_norm [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
            HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResource,
            StateT.run, stateT_map_apply, hp, ↓reduceIte, pmf_norm]
        refine h1.trans (Eq.trans ?_ h2.symm)
        rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
        refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
        have htake := List.take_of_length_le
          ((hst.sign msg sig (hst.pendingSign msg hp) hsig).trans hcut)
        dsimp only [Function.comp_def]
        exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (by rw [htake]) rfl))
  · cases hp : slots.pendingVerify <;>
      uc_norm [corruptRouter, routeNet, sigProtocolCut, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, Machine.comp, sigHybrid, sigResourceCut, sigResource,
        StateT.run, stateT_map_apply, hp]

private theorem mem_support_lowerWith_empty_of_closeProgram {α : Type} {b : ℕ}
    {p : ProbOracleComp OracleSpec.empty α} {y : α}
    (hy : y ∈ (Machine.closeProgram p).eval.support) :
    y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b p) := by
  induction p with
  | pure a =>
    change y ∈ (ProbComp.eval (pure a)).support at hy
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b (pure y))
    rw [ProbOracleComp.lowerWith_pure]
    simp [OracleComp.support]
  | liftBind op cont ih =>
    rcases op with coin | e
    · change y ∈ (Machine.closeProgram
        (ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont)).eval.support at hy
      rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind] at hy
      obtain ⟨u, _, hyu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
        (ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont))
      rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨u, ?_, ih u hyu⟩
      change u ∈ OracleComp.support (ProbOracleComp.sample (ProbComp.unifFin coin))
      rw [ProbOracleComp.support_sample]
      simp [ProbComp.eval_unifFin]
    · exact e.elim

private theorem closeProgram_runFrom_sample {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (coin : ℕ) (cont : Fin (coin + 1) → ProbOracleComp E α)
    (st : M.State) :
    (Machine.closeProgram (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont)
      st)).eval = (ProbComp.unifFin coin).eval.bind fun u =>
        (Machine.closeProgram (M.runFrom (cont u) st)).eval := by
  simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
    Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]

private theorem closeProgram_runFrom_query {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (q : ιE) (cont : E q → ProbOracleComp E α) (st : M.State) :
    (Machine.closeProgram (M.runFrom (ProbOracleComp.query q >>= cont) st)).eval =
      (Machine.closeProgram ((M.handle q).run st)).eval.bind fun y =>
        (Machine.closeProgram (M.runFrom (cont y.1) y.2)).eval := by
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
    ProbComp.eval_bind]

private theorem sigProtocolCut_runFrom_eq_and_fit (S : WordSignatureScheme) {C : Finset (Fin 2)}
    {κ L_msg L_pk L_sig cut : ℕ} (hcut : L_sig ≤ cut) (hL : max L_pk (max L_sig L_msg) + 6 ≤ cut)
    {α : Type} {prog : ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) α} {k : ℕ} (hk : k ≤ L_msg)
    (hprog : OracleComp.IsCostBounded (WordInterface.exec sigPartyPort sigRealNetPort).requestCost
      prog k)
    {st : (corruptRouter C (sigProtocolCut S cut κ C)).State}
    (hst : SigProtStateBounded S L_msg L_pk L_sig st) :
    (Machine.closeProgram ((corruptRouter C (sigProtocolCut S cut κ C)).runFrom prog st)).eval =
        (Machine.closeProgram ((corruptRouter C (sigProtocol S κ C)).runFrom prog st)).eval ∧
      RepliesFitOn (corruptRouter C (sigProtocolCut S cut κ C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) cut cut
        (fun q => q.1.elim) prog st PUnit.unit := by
  induction hprog generalizing st with
  | pure a _ => exact ⟨rfl, .pure a st PUnit.unit⟩
  | liftBind op cont m _ ih =>
    rcases op with coin | q
    · have hm : m ≤ L_msg := by
        simpa only [WordInterface.requestCost, Sum.elim_inl, Nat.add_zero] using hk
      refine ⟨?_, .coin fun u => (ih u hm hst).2⟩
      exact (closeProgram_runFrom_sample (corruptRouter C (sigProtocolCut S cut κ C)) coin cont st
        ).trans ((congrArg _ (funext fun u => (ih u hm hst).1)).trans
          (closeProgram_runFrom_sample (corruptRouter C (sigProtocol S κ C)) coin cont st).symm)
    · have ⟨hq, hm⟩ :
          ((WordInterface.exec sigPartyPort sigRealNetPort).request q).length ≤ L_msg ∧
          m ≤ L_msg := by
        change m + (((WordInterface.exec sigPartyPort sigRealNetPort).request q).length + 1) ≤
          L_msg at hk; omega
      have hstep := closeProgram_sigProtocolCut_handle_eq S (C := C) (κ := κ) hcut q st hst
      have hsupp : ∀ y ∈ (Machine.closeProgram
          (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)).eval.support,
          ((WordInterface.exec sigPartyPort sigRealNetPort).reply q y.1).length ≤ cut ∧
            SigProtStateBounded S L_msg L_pk L_sig y.2 := fun y hy => by
        rw [hstep] at hy
        obtain ⟨hl, hb⟩ := sigProtocol_handle_bounded S hq hst
          (mem_support_lowerWith_empty_of_closeProgram (b := cut) hy)
        exact ⟨hl.trans hL, hb⟩
      have hxe : ∀ x ∈ (ProbOracleComp.runWith (fun q => q.1.elim)
          (ProbOracleComp.lowerWith WordInterface.empty cut
            (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)) PUnit.unit).support,
          x.1 ∈ (Machine.closeProgram
            (((corruptRouter C (sigProtocolCut S cut κ C)).handle q).run st)).eval.support := by
        intro x hx; rw [runWith_lowerWith_empty] at hx
        obtain ⟨y, hy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        exact (Prod.mk.inj heq).1 ▸ hy
      refine ⟨?_, .query (fun x hx => (hsupp x.1 (hxe x hx)).1)
        (fun x hx => (ih x.1.1 hm (hsupp x.1 (hxe x hx)).2).2)⟩
      refine (closeProgram_runFrom_query (corruptRouter C (sigProtocolCut S cut κ C)) q cont st
        ).trans (Eq.trans ?_ (closeProgram_runFrom_query (corruptRouter C (sigProtocol S κ C))
          q cont st).symm)
      rw [hstep]
      refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
      rw [← hstep] at hy; exact (ih y.1 hm (hsupp y hy).2).1

private theorem sigProtocol_init_isPPT (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    IsPPTOn encEnvParam encBits
      (fun e : EnvParam =>
        sigProtCodec.enc <$> (corruptRouter C (sigProtocol S e.secParam C)).init) := by
  have _ := S.keyGen_ppt
  have hcomp : IsPPTOn encEnvParam encBits (fun e : EnvParam =>
      (fun keys => encSigProtFull ⟨{}, keys.1, keys.2, false⟩) <$> S.keyGen e.secParam) := by
    realize_ppt
  exact hcomp.congr fun e => by
    simp only [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, sigHybrid, sigResource, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl

private theorem eval_run_empty_eq_runWith {α : Type} (p : FunctionOracleComp Empty α) :
    (p.run fun _ => pure []).eval =
      (ProbOracleComp.runWith
        (fun q : Empty × List Bool => (q.1.elim : StateT PUnit PMF (List Bool))) p PUnit.unit).map
        Prod.fst := by
  induction p with
  | pure a =>
    simp [ProbOracleComp.run_pure, ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_map]
  | liftBind op cont ih =>
    rcases op with coin | ⟨e, _⟩
    · change ((ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont).run fun _ => pure []).eval =
        (ProbOracleComp.runWith
          (fun q : Empty × List Bool => (q.1.elim : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.sample (ProbComp.unifFin coin) >>= cont) PUnit.unit).map Prod.fst
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map,
        Function.comp_def, ih]
    · exact e.elim

/-- Under `sigExecCutSource ctl`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law (`ProbComp.eval`) of the untruncated real execution of `sigProtocol S` with `A`, for
every `S : WordSignatureScheme` (no `EUFCMA` assumption; `#10521`, `#5293`, `#8377`). -/
theorem isPPT_real_exec_sig_execCut (S : WordSignatureScheme) {Q R : Type}
    (ctl : WordPort Q R) {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : (sigExecCutSource ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput Q R}
    (hZ : (sigExecCutSource ctl).Tests sigPartyPort ctl A C Z) :
    IsPPT encBool (fun κ z => exec (sigProtocol S) A C Z κ z) := by
  let Z' := absorbAdversary C A Z
  have hZ' : Z'.IsPPT sigPartyPort sigRealNetPort := hZ.1.absorbAdversary_of_reachable hA.1 C
    ((hA.1.liftAdversary (party := sigPartyPort)).replyCapOn_of_cost C Z hZ.2)
  obtain ⟨B, hB, hCost⟩ :=
    hasPolyRequestCost_absorbAdversary sigPartyPort sigRealNetPort ctl hA.2 C Z hZ.2
  obtain ⟨keyBound, sigBound, hkeyPT, hsigPT, hsigMono, hKS⟩ := exists_key_sign_bounds S
  let iE := WordInterface.exec sigPartyPort sigRealNetPort
  let cutFn (p : ℕ × List Bool) : ℕ :=
    max (keyBound p.1) (max (sigBound p.1 (B p)) (B p)) + 6
  let g (e : EnvParam) (w : List Bool) : ℕ :=
    8 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length +
    8 * (sigRealNetPort.query (sigRealNetPort.queryDecoder.decode w)).length + 4 * e.replyBound + 12
  have hgrowth :
      PolyBounded (fun x : EnvParam × List Bool => (encProd encEnvParam encBits x).length)
      (fun x => g x.1 x.2) := by
    simpa only [encUnary_apply, List.length_replicate] using (by realize_ppt [g] :
      ComputableInPolyTime (fun x : EnvParam × List Bool => g x.1 x.2)
        (encProd encEnvParam encBits) encUnary).polyBounded_length
  have hrun := WordCodec.isOraclePPTOn_run (Op := iE.Channel) (Ext := Empty)
    (codec := fun _ => sigProtCodec)
    (init := fun e => (corruptRouter C (sigProtocol S e.secParam C)).init)
    (handler := fun e => wordHandle (fun κ C => corruptRouter C (sigProtocolCut S e.replyBound κ C))
      WordInterface.empty iE (fun _ _ => sigProtCodec) ⟨e.secParam, e.replyBound, C⟩)
    (growth := g) hZ' (sigProtocol_init_isPPT S C) (sigProtCut_handler_ppt S C) hgrowth
    (sigProtCut_preserve S C)
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (⟨p.1, cutFn p, p.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by realize_ppt [cutFn]
  refine ((hrun.isPPTOn_runEmptyOracle.preprocess hprep).congr fun ⟨κ, z⟩ => ?_).isPPT
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  dsimp only [Function.comp_def, Machine.run, Machine.link]
  have hinit : (sigProtCodec.enc <$> (corruptRouter C (sigProtocol S κ C)).init).eval =
      (corruptRouter C (sigProtocol S κ C)).init.eval.map sigProtCodec.enc := ProbComp.eval_map _ _
  have hbm : ∀ {α β γ : Type} (p : PMF α) (f : α → β) (g : β → PMF γ),
      (p.map f).bind g = p.bind fun a => g (f a) := fun p f g => by
    rw [← PMF.bind_pure_comp, PMF.bind_bind]; simp only [Function.comp_def, PMF.pure_bind]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
    Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
    ProbComp.eval_bind, ProbComp.eval_map, hinit]
  refine (hbm ((corruptRouter C (sigProtocol S κ C)).init.eval) sigProtCodec.enc _).trans
    (PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_)
  obtain ⟨h0, hkeys⟩ := sigProtocol_init_mem S κ C hs0
  obtain ⟨hpk, hsign⟩ := hKS κ s0.2.1 hkeys
  have hst0 : SigProtStateBounded S (B (κ, z)) (keyBound κ) (sigBound κ (B (κ, z))) s0 :=
    ⟨hpk, fun msg sig hm hsig => (hsign msg sig hsig).trans (hsigMono _ _ _ hm),
      fun _ h => by simp [h0] at h, fun _ h => by simp [h0] at h⟩
  obtain ⟨heq, hfit⟩ := sigProtocolCut_runFrom_eq_and_fit S (by dsimp only [cutFn]; omega)
    (le_rfl : _ ≤ cutFn (κ, z)) le_rfl (hCost κ z) hst0
  have hrw := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    (fun κ C => corruptRouter C (sigProtocolCut S (cutFn (κ, z)) κ C)) WordInterface.empty iE
    (fun _ _ => sigProtCodec) ⟨κ, cutFn (κ, z), C⟩ (cutFn (κ, z)) (Z' κ z)
    (fun q => q.1.elim) s0 PUnit.unit hfit
  rw [runWith_lowerWith_empty] at hrw
  refine (congrArg (PMF.map Prod.fst) (eval_run_empty_eq_runWith _)).trans ?_
  refine (congrArg (PMF.map Prod.fst ∘ PMF.map Prod.fst) hrw).trans ?_
  dsimp only [Function.comp_def]
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map Prod.fst) heq

end Cslib.Crypto.Protocols.UC
