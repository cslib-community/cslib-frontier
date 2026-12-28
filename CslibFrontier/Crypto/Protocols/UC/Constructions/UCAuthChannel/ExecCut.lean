/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Security
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.ExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-capped target hardening for the UC authenticated channel

Advancing `#10521` (and still subject to `#5293` and `#8377`; see the model boundary below).

In `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Realize.lean`, the protocol
`compose (authChannelProtocol D) fsig.toProtocol` emulates `(fauth D.msg).toProtocol` from
`authChannelSource control` into the uncapped target profile
`authChannelTarget Q R := Computational.Profile.all authIdealNetPort`. Because `authChannelTarget`
imposes no `Computational.ExecCap` (`Computational.AdversaryCap` or `Computational.ProtocolCap`)
on the untruncated ideal execution, it does not exclude environment–simulator echo-doubling loops
on unbounded control ports and does not supply the target premise of
`Computational.Witness.isPPT_ideal_exec` (`#10521`).

This module introduces:

* the domain- and simulator-independent source profile `authChannelExecCutSource control` (keeping
  `SteadyAdversaryAdmissible` from `authChannelSource` and adding `HasPolyRequestCost` on
  environments) and the `Computational.Profile.execCut`-hardened ideal target profile
  `authChannelExecCutTarget D control` over `(fauth D.msg).toProtocol`;
* a universal-state `AdversaryRequestCostBounded` certificate for `authChannelSim D` (requiring only
  a polynomial length bound on `AuthChanDomains.msg`), which lifts to `compSim (authChannelSim D) A`
  via `AdversaryRequestCostBounded.compSim`;
* ideal-side `execCap_fauth_authChannelSim_of_cost` and
  `execCap_fauth_compSim_authChannelSim_of_cost` (via `Computational.adversaryCap_compSim_of_cost`,
  with no `SteadyAdversaryAdmissible` premise), specializing the general `fauth` caps of
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/ExecCut.lean`;
* real-side `protocolCap_authChannel_of_cost` (requiring only a polynomial domain length bound,
  `AdversaryRequestCostBounded`, and `HasPolyRequestCost`) and `execCap_authChannel_of_cost` (no
  `SteadyAdversaryAdmissible` premise);
* uniform closed strict-PPT output laws (`IsPPT encBool`) for untruncated ideal and real executions
  (`isPPT_ideal_exec_authChannel_dummy_execCut`, `isPPT_ideal_exec_authChannel_execCut`,
  `isPPT_real_exec_authChannel_execCut`) requiring only `AdversaryRequestCostBounded` and
  `HasPolyRequestCost` (no `SteadyAdversaryAdmissible`);
* asymptotic (`authChannelExecCutDummyWitness`, `authChannelExecCutWitness`,
  `authChannel_emulatesOn_execCut_admissible`) and zero-error concrete
  (`ConcreteProfile.ofPPTBudget` and `ConcreteProfile.ofRuntime`) witnesses and emulation into
  `authChannelExecCutTarget D control`.

## Model boundary

Every result holds in this library's two-party (`Fin 2`), single-message, static-corruption,
pull-based, uniform strict-PPT word-port UC model over ideal `fsig` and embedded key-registration
`fauth D.key`, and is neither unrestricted `Computational.Realizes` nor
`Computational.BoundedEmulation` nor the interactive Turing machine UC theorem of [Canetti2004] or
[Canetti2020]:

* **Adversaries (`#5293`):** `authChannelExecCutSource` retains `SteadyAdversaryAdmissible` on
  general adversaries `A` because `authChannelSim D` returns words from its internal `SigState`
  copy of `fsig`, so `isPPT_compSim_authChannelSim` certifies `(compSim (authChannelSim D) A).IsPPT`
  via `PPTCertificate.isPPT_comp_of_steady`. By contrast, `execCap_authChannel_of_cost`,
  `execCap_fauth_compSim_authChannelSim_of_cost`, `isPPT_ideal_exec_authChannel_execCut`, and
  `isPPT_real_exec_authChannel_execCut` assume only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` (strictly weaker than `SteadyAdversaryAdmissible`).
* **Environments (`#10521`):** admitted environments satisfy `HasPolyRequestCost`, carrying a
  uniform polynomial-time computable unary bound on total per-run `WordInterface.requestCost` over
  all (possibly untruncated) oracle replies.
* **Protocol strict PPT and domains:** this leaf module does not add `HybridProtocol.IsPPT` for
  `authChannelProtocol D`; `isPPT_real_exec_authChannel_execCut` transfers the closed strict-PPT
  output law from `isPPT_ideal_exec_authChannel_execCut` along `eval_exec_authChannel_eq`. Concrete
  and asymptotic emulation witnesses require `AuthChanDomains.Efficient D` (no computational
  hardness assumption, since `fsig` is ideal).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authChannelExecCutSource`: domain- and simulator-independent
  execution-capped source profile for `compose (authChannelProtocol D) fsig.toProtocol`.
* `Cslib.Crypto.Protocols.UC.authChannelExecCutTarget`: `Computational.Profile.execCut`-hardened
  ideal target profile for `(fauth D.msg).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.authChannelExecCutSource_eligible_dummy`: `dummyAdversary` is eligible
  under `authChannelExecCutSource authChannelRealNetPort`.
* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_authChannelSim`: per-activation
  `AdversaryRequestCostBounded` bound for `authChannelSim D`.
* `Cslib.Crypto.Protocols.UC.execCap_fauth_authChannelSim_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fauth_compSim_authChannelSim_of_cost`: ideal-side `ExecCap`
  bounds for `fauth D.msg` against `authChannelSim D` and `compSim (authChannelSim D) A`.
* `Cslib.Crypto.Protocols.UC.protocolCap_authChannel_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_authChannel_of_cost`: real-side `ProtocolCap` and `ExecCap`
  bounds for `compose (authChannelProtocol D) fsig.toProtocol`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authChannel_dummy_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authChannel_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_authChannel_execCut`: uniform closed strict-PPT output
  laws for untruncated executions.
* `Cslib.Crypto.Protocols.UC.authChannelExecCutDummyWitness`,
  `Cslib.Crypto.Protocols.UC.authChannelExecCutWitness`,
  `Cslib.Crypto.Protocols.UC.authChannel_emulatesOn_execCut_admissible`: asymptotic
  `Profile.execCut`-hardened witnesses and `Computational.EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.authChannelExecCutPPTBudgetDummyWitness`,
  `Cslib.Crypto.Protocols.UC.authChannelExecCutPPTBudgetWitness`,
  `Cslib.Crypto.Protocols.UC.authChannel_concreteEmulates_execCut_pptBudget`,
  `Cslib.Crypto.Protocols.UC.authChannelExecCutRuntimeDummyWitness`,
  `Cslib.Crypto.Protocols.UC.authChannelExecCutRuntimeWitness`,
  `Cslib.Crypto.Protocols.UC.authChannel_concreteEmulates_execCut_runtime`: zero-error concrete
  `Profile.execCut`-hardened witnesses and `Computational.ConcreteEmulates` over `PPTEnvBudget` and
  `RuntimeBudget`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision; section locator not
  verified): authentication from signatures and registered keys.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Execution-capped source and ideal target profiles -/

/-- Library construction (no cited definition): domain- and simulator-independent execution-capped
source profile for `compose (authChannelProtocol D) fsig.toProtocol` over control port `control`
(`#10521`, `#5293`, `#8377`). Shares `authChannelRealNetPort` and `SteadyAdversaryAdmissible` with
`authChannelSource`, imposes no restriction on the static corruption set `C : Finset (Fin 2)`, and
requires `HasPolyRequestCost` on admitted environments (entailing real-side `Computational.ExecCap`
for polynomially length-bounded `D` via `execCap_authChannel_of_cost`). -/
@[expose] def authChannelExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R where
  network := authChannelRealNetPort
  adversary A := SteadyAdversaryAdmissible authChannelRealNetPort control A
  tester _ _ Z := HasPolyRequestCost authPartyPort control Z

/-- Library construction (no cited definition): `Computational.Profile.execCut`-hardened ideal
target profile for `(fauth D.msg).toProtocol` over control port `control` (`#10521`), on
`(authPartyPort, authBack)` (whose routed network port is `authIdealNetPort`). Enforces full
ideal-side `Computational.ExecCap` (`Computational.AdversaryCap` and `Computational.ProtocolCap`)
on every admitted test and supplies the target premise of
`Computational.Witness.isPPT_ideal_exec`. -/
@[expose] def authChannelExecCutTarget (D : AuthChanDomains) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R :=
  Computational.Profile.execCut authPartyPort authBack control (fauth D.msg).toProtocol

/-- `dummyAdversary` satisfies `authChannelExecCutSource` eligibility over
`authChannelRealNetPort`, independently of `D`. -/
theorem authChannelExecCutSource_eligible_dummy :
    (authChannelExecCutSource authChannelRealNetPort).Eligible authChannelRealNetPort
      (dummyAdversary 2 AuthChanRealQ AuthChanRealR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 authChannelRealNetPort,
    steadyAdversaryAdmissible_dummy 2 authChannelRealNetPort⟩

/-! ### Private cost and transfer helpers -/

private theorem length_authIdealQuery_send (m : List Bool) :
    (authIdealNetPort.query (.inl ((0 : Fin 2), .send m))).length ≤ m.length + 5 := by
  have h0 : (encFinEnum (Fin 2) 0).length ≤ 1 := by decide
  have hm : (authIn.query (.send m)).length = m.length + 1 := rfl
  enc_len [authIdealNetPort, WordPort.sum, authPartyPort, WordPort.party, hm]

private theorem eval_exec_authChannel_eq_compSim (D : AuthChanDomains) {Q R : Type}
    (A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    (exec (compose (authChannelProtocol D) fsig.toProtocol) A C Z κ z).eval =
      (exec (fauth D.msg).toProtocol (compSim (authChannelSim D) A) C Z κ z).eval :=
  (congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z)).trans
    ((eval_exec_authChannel_eq D C (absorbAdversary C A Z) κ z).trans
      (congrArg ProbComp.eval (exec_compSim _ (authChannelSim D) A C Z κ z)).symm)

/-! ### Simulator request-cost bounds -/

/-- `authChannelSim D` satisfies `AdversaryRequestCostBounded` whenever `D.msg` is polynomially
length-bounded (no computability hypothesis on `D` and no bounds on `D.key` or `D.sig`): each
activation issues at most `.inr .leak`, an optional `.inl (0, .send m)` for a clean latched
`m` in `D.msg κ`, and an optional `.inr .release`. -/
theorem adversaryRequestCostBounded_authChannelSim (D : AuthChanDomains)
    (hmsg : ∃ ℓ : Polynomial ℕ, ∀ κ w, D.msg κ w → w.length ≤ ℓ.eval κ) :
    AdversaryRequestCostBounded authIdealNetPort authChannelRealNetPort (authChannelSim D) := by
  obtain ⟨ℓ, hℓ⟩ := hmsg
  let iN := WordInterface.net authIdealNetPort
  refine ⟨fun p _ => ℓ.eval p.secParam + 16, ?_, fun p req s => ?_⟩
  · have hell : PolyBounded (fun x : PPTParam 2 × List Bool =>
        (encProd (encPPTParam 2) encBits x).length) (fun x => ℓ.eval x.1.secParam) :=
      PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
        (by growth_poly)
    growth_poly [hell]
  · rcases authChannelRealNetPort.queryDecoder.decode req with _ | a
    · exact .pure _ _
    · have hback (b : AuthBackdoor) : iN.requestCost (.inr (.inr b)) = 3 := by
        cases b <;> simp [iN, WordInterface.requestCost, WordInterface.net, authIdealNetPort,
          WordPort.sum, authBack, WordPort.ofDecoder, AuthBackdoor.equivBool]
      refine (OracleComp.IsCostBounded.bind (m := ℓ.eval p.secParam + 13)
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := iN.requestCost) _)) fun w => ?_).mono
        ((Nat.add_le_add_right (hback .leak).le _).trans
          (show 3 + _ ≤ ℓ.eval p.secParam + 16 from by omega))
      have hobs := (authChanObserve_bounds (D := D) p.secParam p.corrupted w s.1 s.2).1
      have hcl := AuthMove.isClean hobs (authChanStep_move (D := D) (κ := p.secParam)
        (C := p.corrupted) a hobs (authChanObserve D p.secParam p.corrupted w s).2)
      set y := authChanStep D p.secParam p.corrupted a
        (authChanObserve D p.secParam p.corrupted w s)
      refine (OracleComp.IsCostBounded.bind (n := ℓ.eval p.secParam + 13) ?_
        fun _ => .pure _ 0).mono (Nat.add_zero _).le
      dsimp only [authChanFlush]
      cases hl : y.2.1.latched with
      | none => exact .pure _ _
      | some m =>
        have hq (q : RoutedNetQ 2 AuthInput AuthBackdoor) {n : ℕ}
            (hn : iN.requestCost (.inr q) ≤ n) : OracleComp.IsCostBounded iN.requestCost
              ((fun _ => ()) <$>
                queryNet (NetR := RoutedNetR (List Bool) (Option (List Bool))) q) n :=
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).mono hn
        have hqRel := hq (.inr .release) (hback .release).le
        have hqSend := hq (.inl ((0 : Fin 2), .send m)) (Nat.succ_le_succ
          ((length_authIdealQuery_send m).trans
            (Nat.add_le_add_right (hℓ p.secParam m (hcl.latched m hl)) 5)))
        split_ifs
        · exact .pure _ _
        · simpa only [queryNetAll, List.foldlM_cons, List.foldlM_nil] using
            (hqSend.bind fun _ => hqRel.bind fun _ => .pure _ 0).mono (by omega)
        · simpa only [queryNetAll, List.foldlM_cons, List.foldlM_nil] using
            (hqRel.bind fun _ => .pure _ 0).mono (by omega)

/-! ### Ideal-side `ExecCap` for `authChannelSim` against `fauth` -/

/-- Ideal-side `Computational.ExecCap` for `authChannelSim D` against `(fauth D.msg).toProtocol`
under `D.Efficient` and `HasPolyRequestCost` on `Z` (no `Z.IsPPT` required; `#10521`). -/
theorem execCap_fauth_authChannelSim_of_cost (D : AuthChanDomains) (hD : D.Efficient)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR)
    (hZ : HasPolyRequestCost authPartyPort authChannelRealNetPort Z) :
    Computational.ExecCap authPartyPort authBack authChannelRealNetPort
      (fauth D.msg).toProtocol (authChannelSim D) C Z :=
  execCap_fauth_of_cost hD.msg_poly authChannelRealNetPort (isPPT_authChannelSim D hD)
    (adversaryRequestCostBounded_authChannelSim D
      (hD.dom_length.imp fun _ h κ w hw => h κ w (.inl hw))) C Z hZ

/-- Ideal-side `Computational.ExecCap` for `compSim (authChannelSim D) A` against
`(fauth D.msg).toProtocol` under `D.Efficient`, `A.IsPPT`, `AdversaryRequestCostBounded`, and
`HasPolyRequestCost` (no `SteadyAdversaryAdmissible` or `Z.IsPPT` required; `#10521`, `#5293`). -/
theorem execCap_fauth_compSim_authChannelSim_of_cost (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT authChannelRealNetPort control)
    (hACost : AdversaryRequestCostBounded authChannelRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : HasPolyRequestCost authPartyPort control Z) :
    Computational.ExecCap authPartyPort authBack control
      (fauth D.msg).toProtocol (compSim (authChannelSim D) A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost authPartyPort authChannelRealNetPort authIdealNetPort
      control (isPPT_authChannelSim D hD) hA hACost C Z hZ,
    protocolCap_fauth_of_length
      (hD.dom_length.imp fun _ h κ w hw => h κ w (.inl hw)) _ C Z⟩

/-! ### Real-side `ProtocolCap` and `ExecCap` for `authChannelProtocol` over `fsig` -/

private theorem authRealMachine_step_bounds (D : AuthChanDomains) {L κ : ℕ}
    (hL : ∀ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ L)
    (C : Finset (Fin 2)) (q : (Fin 2 × AuthInput) ⊕ AuthChanRealQ)
    (p : AuthChanState) (e : SigState)
    {x : protocolSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR q ×
      (authRealMachine D κ C).State}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (((authRealMachine D κ C).handle q).run ((p, e) : AuthChanState × SigState)))) :
    let iE := WordInterface.exec authPartyPort authChannelRealNetPort
    (iE.reply q x.1).length ≤ (encSigState e).length + 3 * L + 7 ∧
      (encSigState x.2.2).length ≤
        (encSigState e).length + 8 * L + 12 * (iE.request q).length + 24 := by
  intro iE
  have hcl := AuthChanState.clean_isClean D κ p
  have take_pure : ∀ {y}, ((authRealMachine D κ C).handle q).run
      ((p, e) : AuthChanState × SigState) = pure y → x = y :=
    fun h => OracleComp.eq_of_mem_supportWith_pure (h ▸ hx)
  have hsame k : (encSigState e).length ≤ (encSigState e).length + 8 * L + 12 * k + 24 := by omega
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | (aq | wq) | sq
  · by_cases hi : i ∈ C
    · obtain rfl := take_pure (authRealMachine_handle_inl_of_mem D κ C hi inp (p, e))
      exact ⟨Nat.zero_le _, hsame _⟩
    · rcases eq_or_ne i 0 with rfl | hi0
      · obtain rfl := take_pure (authRealMachine_handle_sender D κ C hi inp p e)
        refine ⟨Nat.zero_le _, ?_⟩
        dsimp only [authChanSend, AuthChanState.onSend]
        cases (p.clean D κ).fresh D κ inp with
        | none => exact hsame _
        | some _ =>
          exact (length_encSigState_fsigOnInput_le 0 .keyGen e).trans
            (show _ + 8 * 0 + 12 ≤ _ by omega)
      · obtain rfl : i = 1 := by fin_cases i <;> simp_all
        obtain rfl := take_pure (authRealMachine_handle_receiver D κ C hi inp p e)
        refine ⟨?_, hsame _⟩
        cases inp with
        | send _ => exact Nat.zero_le _
        | recv =>
          change (encOption authIn.reply (p.clean D κ).latched).length ≤ _
          cases hl : (p.clean D κ).latched with
          | none => exact Nat.zero_le _
          | some m =>
            have hm := hL m (.inl (hcl.latched m hl))
            enc_len [authIn]
  · obtain rfl := take_pure (authRealMachine_handle_inr_inl D κ C i inp p e)
    exact ⟨show 1 ≤ _ from by omega, hsame _⟩
  · obtain rfl := take_pure (authRealMachine_handle_net D κ C (.inl (.inl aq)) p e)
    have hr := length_authIdealNetPort_reply_authRouted_le D.key C aq (p.clean D κ).reg
      fun pk hpk => hL pk (.inr (.inl (hcl.key pk hpk)))
    exact ⟨by enc_len [iE, WordInterface.exec, WordInterface.sum, WordInterface.net, authChanStep,
      authChannelRealNetPort, Computational.outerNetPort, WordPort.sum, authChanRawPort], hsame _⟩
  · obtain rfl := take_pure (authRealMachine_handle_net D κ C (.inl (.inr wq)) p e)
    exact ⟨(authWireReply_le D hL wq p).trans (by omega),
      (authWireStep_sig_le D hL C wq p e).trans
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _) 24)⟩
  · obtain rfl := take_pure (authRealMachine_handle_net D κ C (.inr sq) p e)
    obtain ⟨hsr, hss⟩ := length_sigIdealNetPort_sigRoutedNet_le C sq e
    dsimp only [sigIdealNetPort, WordPort.sum] at hsr hss
    exact ⟨by enc_len [iE, WordInterface.exec, WordInterface.sum, WordInterface.net, authChanStep,
      authChannelRealNetPort, Computational.outerNetPort, WordPort.sum],
      by enc_len [iE, WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inr,
        authChanStep, authChannelRealNetPort, Computational.outerNetPort, WordPort.sum]⟩

/-- Real-side `Computational.ProtocolCap` for `compose (authChannelProtocol D) fsig.toProtocol`
whenever all three domains of `D` are polynomially length-bounded, `A` is
`AdversaryRequestCostBounded`, and `Z` is `HasPolyRequestCost` (no domain computability,
`A.IsPPT`, `Z.IsPPT`, or `SteadyAdversaryAdmissible` required; `#10521`). -/
theorem protocolCap_authChannel_of_cost (D : AuthChanDomains)
    (hD_len : ∃ ℓ : Polynomial ℕ, ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hACost : AdversaryRequestCostBounded authChannelRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : HasPolyRequestCost authPartyPort control Z) :
    Computational.ProtocolCap authPartyPort authChanSubPort
      (compose (authChannelProtocol D) fsig.toProtocol) A C Z := by
  obtain ⟨ℓ, hℓ⟩ := hD_len
  obtain ⟨c, d, -, -, hcd⟩ :=
    ControlTime.exists_le_gluePoly (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
  obtain ⟨B, hB, hAbs⟩ :=
    hasPolyRequestCost_absorbAdversary authPartyPort authChannelRealNetPort control hACost C Z hZ
  let L (κ : ℕ) := c * (κ + 1) ^ d
  let G (κ : ℕ) := 8 * L κ + 24
  let Smax (e : EnvParam) := 18 + B (e.secParam, e.aux) * G e.secParam
  let cap (e : EnvParam) := Smax e + 3 * L e.secParam + 7
  refine ⟨cap, by realize_ppt [cap, Smax, G, L], fun e State oracle sO s0 hs0 => ?_⟩
  have hrec : ∀ {α : Type} {prog : ProbOracleComp
      (protocolSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) α} {k : ℕ},
      OracleComp.IsCostBounded
        (WordInterface.exec authPartyPort authChannelRealNetPort).requestCost prog k →
      ∀ (s : AuthChanState × SigState) (t : State),
        (encSigState s.2).length + k * G e.secParam ≤ Smax e →
        RepliesFitOn (authRealMachine D e.secParam C) WordInterface.empty
          (WordInterface.exec authPartyPort authChannelRealNetPort) e.replyBound (cap e)
          oracle prog s t := by
    intro α prog k hk
    induction hk with
    | pure a _ => exact fun _ _ _ => .pure a _ _
    | liftBind op cont m _ ih =>
      intro s t hs
      cases op with
      | inl _ => exact .coin fun u => ih u s t hs
      | inr q =>
        have hstep {x} (hx : x ∈ OracleComp.support _) := authRealMachine_step_bounds
          (L := L e.secParam) D (fun w hw => (hℓ e.secParam w hw).trans (hcd e.secParam)) C q
          s.1 s.2 (x := x) (ProbOracleComp.lowerWith_empty_eq_zero e.replyBound _ ▸ hx)
        refine .query (fun x hx =>
          (hstep (ProbOracleComp.mem_support_of_mem oracle hx)).1.trans (by
            dsimp only [cap]
            omega)) fun x hx => ih x.1.1 x.1.2 x.2 ?_
        have hst := (hstep (ProbOracleComp.mem_support_of_mem oracle hx)).2
        set r := ((WordInterface.exec authPartyPort authChannelRealNetPort).request q).length
        have hrG : 12 * r ≤ r * G e.secParam := Nat.mul_comm 12 r ▸
          Nat.mul_le_mul_left r (Nat.le_trans (by decide) (Nat.le_add_left 24 _))
        change (encSigState s.2).length + (m + (r + 1)) * G e.secParam ≤ Smax e at hs
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hs
        dsimp only [G, L] at hs hrG hst ⊢
        omega
  have hs0' : s0 = ({ reg := { secParam := e.secParam } },
      { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) :=
    (PMF.mem_support_pure_iff _ _).mp (authRealMachine_init D e.secParam C ▸ hs0)
  refine hrec (hAbs e.secParam e.aux) s0 sO ?_
  rw [hs0', length_encSigState]
  enc_len [Smax]

/-- Real-side `Computational.ExecCap` for `compose (authChannelProtocol D) fsig.toProtocol` under
polynomially length-bounded domains `D`, `A.IsPPT`, `AdversaryRequestCostBounded`, and
`HasPolyRequestCost` (no `SteadyAdversaryAdmissible` or `Z.IsPPT` required; `#10521`, `#5293`). -/
theorem execCap_authChannel_of_cost (D : AuthChanDomains)
    (hD_len : ∃ ℓ : Polynomial ℕ, ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT authChannelRealNetPort control)
    (hACost : AdversaryRequestCostBounded authChannelRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : HasPolyRequestCost authPartyPort control Z) :
    Computational.ExecCap authPartyPort authChanSubPort control
      (compose (authChannelProtocol D) fsig.toProtocol) A C Z :=
  ⟨(hA.liftAdversary (party := authPartyPort)).replyCapOn_of_cost C Z hZ,
    protocolCap_authChannel_of_cost D hD_len control hACost C Z hZ⟩

/-! ### Uniform closed strict-PPT execution output laws -/

/-- Uniform closed strict-PPT output law for untruncated
`exec (fauth D.msg).toProtocol (authChannelSim D) C Z` under `D.Efficient` and
`authChannelExecCutSource` test admission (`#10521`). -/
theorem isPPT_ideal_exec_authChannel_dummy_execCut (D : AuthChanDomains) (hD : D.Efficient)
    (C : Finset (Fin 2))
    {Z : Environment 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR}
    (hZ : (authChannelExecCutSource authChannelRealNetPort).Tests authPartyPort
      authChannelRealNetPort (dummyAdversary 2 AuthChanRealQ AuthChanRealR) C Z) :
    IsPPT encBool (fun κ z => exec (fauth D.msg).toProtocol (authChannelSim D) C Z κ z) :=
  isPPT_exec_fauth_of_cost hD.msg_poly authChannelRealNetPort (isPPT_authChannelSim D hD)
    (adversaryRequestCostBounded_authChannelSim D
      (hD.dom_length.imp fun _ h κ w hw => h κ w (.inl hw))) C Z hZ.1 hZ.2

/-- Uniform closed strict-PPT output law for untruncated
`exec (fauth D.msg).toProtocol (compSim (authChannelSim D) A) C Z` under `D.Efficient`, `A.IsPPT`,
`AdversaryRequestCostBounded`, and `authChannelExecCutSource` test admission (no
`SteadyAdversaryAdmissible` required; `#10521`, `#5293`). -/
theorem isPPT_ideal_exec_authChannel_execCut (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT authChannelRealNetPort control)
    (hACost : AdversaryRequestCostBounded authChannelRealNetPort control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 AuthInput (List Bool) Q R}
    (hZ : (authChannelExecCutSource control).Tests authPartyPort control A C Z) :
    IsPPT encBool (fun κ z => exec (fauth D.msg).toProtocol
      (compSim (authChannelSim D) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := authPartyPort)).replyCapOn_of_cost C Z hZ.2
  have hAZ := hZ.1.absorbAdversary_of_reachable hA C hcapA
  have hcostAZ := hasPolyRequestCost_absorbAdversary authPartyPort authChannelRealNetPort control
    hACost C Z hZ.2
  exact (isPPT_ideal_exec_authChannel_dummy_execCut D hD C ⟨hAZ, hcostAZ⟩).congr fun κ z => by
    rw [exec_compSim]

/-- Uniform closed strict-PPT output law for untruncated real execution
`exec (compose (authChannelProtocol D) fsig.toProtocol) A C Z` under `D.Efficient`, `A.IsPPT`,
`AdversaryRequestCostBounded`, and `authChannelExecCutSource` test admission (no
`SteadyAdversaryAdmissible` required; `#10521`, `#5293`), transferred from
`isPPT_ideal_exec_authChannel_execCut` along `eval_exec_authChannel_eq`. -/
theorem isPPT_real_exec_authChannel_execCut (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : A.IsPPT authChannelRealNetPort control)
    (hACost : AdversaryRequestCostBounded authChannelRealNetPort control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 AuthInput (List Bool) Q R}
    (hZ : (authChannelExecCutSource control).Tests authPartyPort control A C Z) :
    IsPPT encBool (fun κ z => exec (compose (authChannelProtocol D) fsig.toProtocol) A C Z κ z) :=
  (isPPT_ideal_exec_authChannel_execCut D hD control hA hACost C hZ).congr fun κ z =>
    (eval_exec_authChannel_eq_compSim D A C Z κ z).symm

/-! ### Asymptotic `Profile.execCut`-hardened witnesses and `EmulatesOn` -/

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] / [Canetti2020]; single-message,
pull-based two-party model over ideal `fsig` and embedded `fauth D.key`, `dummyAdversary` only,
and `HasPolyRequestCost` on environments): under `D.Efficient`, `authChannelSim D` simulates
`dummyAdversary` directly into `authChannelExecCutTarget D authChannelRealNetPort` with zero error
across all static corruption sets `C ⊆ Fin 2`. -/
theorem authChannelExecCutDummyWitness (D : AuthChanDomains) (hD : D.Efficient) :
    Computational.Witness authPartyPort authChannelRealNetPort
      (authChannelExecCutSource authChannelRealNetPort)
      (authChannelExecCutTarget D authChannelRealNetPort)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      (dummyAdversary 2 AuthChanRealQ AuthChanRealR) (authChannelSim D) :=
  (authChannelDummyWitness D hD).mono id (fun _ _ hZ => ⟨hZ.1, trivial⟩)
    fun C Z hZ _ => ⟨hZ.1, execCap_fauth_authChannelSim_of_cost D hD C Z hZ.2⟩

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] / [Canetti2020]; single-message,
pull-based two-party model over ideal `fsig` and embedded `fauth D.key`,
`SteadyAdversaryAdmissible` `#5293`, and `HasPolyRequestCost` on environments): under
`D.Efficient`, `compSim (authChannelSim D) A` simulates any `authChannelExecCutSource`-eligible
adversary `A` into `authChannelExecCutTarget D control` with zero error across all static
corruption sets `C ⊆ Fin 2`. -/
theorem authChannelExecCutWitness (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : (authChannelExecCutSource control).Eligible control A) :
    Computational.Witness authPartyPort control
      (authChannelExecCutSource control) (authChannelExecCutTarget D control)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      A (compSim (authChannelSim D) A) :=
  (authChannelWitness D hD control A hA).mono id (fun _ _ hZ => ⟨hZ.1, trivial⟩)
    fun C Z hZ _ => ⟨hZ.1, execCap_fauth_compSim_authChannelSim_of_cost D hD control hA.1
      hA.2.requestCostBounded C Z hZ.2⟩

/-- Library construction advancing `#10521` (not unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, or ITM UC [Canetti2004] / [Canetti2020];
`SteadyAdversaryAdmissible` `#5293` and `HasPolyRequestCost` on environments): under `D.Efficient`,
`compose (authChannelProtocol D) fsig.toProtocol` computationally emulates
`(fauth D.msg).toProtocol` from `authChannelExecCutSource control` into the
`Computational.Profile.execCut`-hardened target `authChannelExecCutTarget D control` at every
control port `control`. -/
theorem authChannel_emulatesOn_execCut_admissible (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn authPartyPort control
      (authChannelExecCutSource control) (authChannelExecCutTarget D control)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol :=
  fun _ hA => ⟨_, authChannelExecCutWitness D hD control hA⟩

/-! ### Concrete zero-error `Profile.execCut`-hardened witnesses and `ConcreteEmulates` -/

/-- Zero-error `PPTEnvBudget`-indexed `Computational.ConcreteWitness` pairing `dummyAdversary`
directly with `authChannelSim D` into `authChannelExecCutTarget D authChannelRealNetPort` at any
reply-cap floor `minCap` (`#10521`, `#8377`; same model boundary as
`authChannelExecCutDummyWitness`). -/
theorem authChannelExecCutPPTBudgetDummyWitness (D : AuthChanDomains) (hD : D.Efficient)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofPPTBudget authPartyPort authChannelRealNetPort
        (authChannelExecCutSource authChannelRealNetPort) minCap)
      (Computational.ConcreteProfile.ofPPTBudget authPartyPort authChannelRealNetPort
        (authChannelExecCutTarget D authChannelRealNetPort) minCap)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      (dummyAdversary 2 AuthChanRealQ AuthChanRealR) (authChannelSim D)
      (fun _ r => r) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_authChannelSim D hD, trivial⟩
    (fun _ _ C Z _ h => ⟨execCap_fauth_authChannelSim_of_cost D hD C Z h.1, h.2.1, h.2.2⟩)
    (eval_exec_authChannel_eq D)

/-- Zero-error `PPTEnvBudget`-indexed `Computational.ConcreteWitness` pairing any
`authChannelExecCutSource`-eligible adversary `A` with `compSim (authChannelSim D) A` into
`authChannelExecCutTarget D control` (`#10521`, `#5293`, `#8377`). -/
theorem authChannelExecCutPPTBudgetWitness (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R) (minCap : ℕ → ℕ)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : (authChannelExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofPPTBudget authPartyPort control
        (authChannelExecCutSource control) minCap)
      (Computational.ConcreteProfile.ofPPTBudget authPartyPort control
        (authChannelExecCutTarget D control) minCap)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      A (compSim (authChannelSim D) A) (fun _ r => r) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_compSim_authChannelSim D hD hA.2, trivial⟩
    (fun _ _ C Z _ h => ⟨execCap_fauth_compSim_authChannelSim_of_cost D hD control hA.1
      hA.2.requestCostBounded C Z h.1, h.2.1, h.2.2⟩)
    (eval_exec_authChannel_eq_compSim D A)

/-- Zero-error `PPTEnvBudget`-indexed `Computational.ConcreteEmulates` from
`authChannelExecCutSource control` into `authChannelExecCutTarget D control` with identity cost
transformer (`#10521`, `#5293`, `#8377`). -/
theorem authChannel_concreteEmulates_execCut_pptBudget (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofPPTBudget authPartyPort control
        (authChannelExecCutSource control) minCap)
      (Computational.ConcreteProfile.ofPPTBudget authPartyPort control
        (authChannelExecCutTarget D control) minCap)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, authChannelExecCutPPTBudgetWitness D hD control minCap hA⟩

/-- Zero-error `RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing `dummyAdversary`
directly with `authChannelSim D` into `authChannelExecCutTarget D authChannelRealNetPort` at any
reply-cap floor `minCap` (`#10521`, `#8377`; same model boundary as
`authChannelExecCutDummyWitness`). -/
theorem authChannelExecCutRuntimeDummyWitness (D : AuthChanDomains) (hD : D.Efficient)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime authPartyPort authChannelRealNetPort
        (authChannelExecCutSource authChannelRealNetPort) minCap)
      (Computational.ConcreteProfile.ofRuntime authPartyPort authChannelRealNetPort
        (authChannelExecCutTarget D authChannelRealNetPort) minCap)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      (dummyAdversary 2 AuthChanRealQ AuthChanRealR) (authChannelSim D)
      (fun _ r => r) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_authChannelSim D hD, trivial⟩
    (fun _ _ C Z _ h => ⟨execCap_fauth_authChannelSim_of_cost D hD C Z h.1, h.2.1, h.2.2⟩)
    (eval_exec_authChannel_eq D)

/-- Zero-error `RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any
`authChannelExecCutSource`-eligible adversary `A` with `compSim (authChannelSim D) A` into
`authChannelExecCutTarget D control` (`#10521`, `#5293`, `#8377`). -/
theorem authChannelExecCutRuntimeWitness (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R) (minCap : ℕ → ℕ)
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : (authChannelExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime authPartyPort control
        (authChannelExecCutSource control) minCap)
      (Computational.ConcreteProfile.ofRuntime authPartyPort control
        (authChannelExecCutTarget D control) minCap)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      A (compSim (authChannelSim D) A) (fun _ r => r) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_compSim_authChannelSim D hD hA.2, trivial⟩
    (fun _ _ C Z _ h => ⟨execCap_fauth_compSim_authChannelSim_of_cost D hD control hA.1
      hA.2.requestCostBounded C Z h.1, h.2.1, h.2.2⟩)
    (eval_exec_authChannel_eq_compSim D A)

/-- Zero-error `RuntimeBudget`-indexed `Computational.ConcreteEmulates` from
`authChannelExecCutSource control` into `authChannelExecCutTarget D control` with identity cost
transformer (`#10521`, `#5293`, `#8377`). -/
theorem authChannel_concreteEmulates_execCut_runtime (D : AuthChanDomains) (hD : D.Efficient)
    {Q R : Type} (control : WordPort Q R) (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime authPartyPort control
        (authChannelExecCutSource control) minCap)
      (Computational.ConcreteProfile.ofRuntime authPartyPort control
        (authChannelExecCutTarget D control) minCap)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      (fun _ r => r) (fun _ _ => 0) :=
  fun _ hA => ⟨_, authChannelExecCutRuntimeWitness D hD control minCap hA⟩

end Cslib.Crypto.Protocols.UC
