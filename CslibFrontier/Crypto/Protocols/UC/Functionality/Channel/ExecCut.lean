/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution caps and closed output laws for the ideal authenticated channel `fauth`

Ideal-side `Computational.ProtocolCap` and `Computational.ExecCap` bounds, and the uniform closed
strict-PPT output law, for untruncated executions of `(fauth dom).toProtocol` on
`(authPartyPort, authBack)` against an arbitrary ideal adversary `Sim` (`#10521`). These are the
target-side premises of `Computational.Profile.execCut` for any construction that realizes `fauth`,
and depend on no particular protocol or simulator; they are used by
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/ExecCut.lean`. They live apart from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/PPT.lean` so that importers of the `fauth`
codecs do not import `CslibFrontier/Crypto/Protocols/UC/PPT/Concrete.lean`.

## Model boundary

All statements hold in this library's two-party, single-message, static-corruption, pull-based
uniform strict-PPT word-port model (`#5293`, `#8377`); no equivalence to the interactive Turing
machine formulation of [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.protocolCap_fauth_of_length`: `ProtocolCap` for every adversary and
  environment when `dom` is polynomially length-bounded.
* `Cslib.Crypto.Protocols.UC.protocolCap_fauth_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_fauth_of_cost`: `ProtocolCap` and `ExecCap` for polynomial-time
  decidable `dom` (no length bound) under `AdversaryRequestCostBounded` and `HasPolyRequestCost`.
* `Cslib.Crypto.Protocols.UC.isPPT_exec_fauth_of_cost`: uniform closed strict-PPT output law for the
  untruncated execution under the same request-cost conditions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the UC framework and the message
  authentication functionality. The word-port execution caps here are a library construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Whenever `dom` is polynomially length-bounded, `(fauth dom).toProtocol` satisfies
`Computational.ProtocolCap` against every adversary `Sim`, corruption set `C`, and environment
`Z` (no `ComputableInPolyTime`, `AdversaryRequestCostBounded`, or `HasPolyRequestCost` needed). -/
theorem protocolCap_fauth_of_length {dom : ℕ → List Bool → Bool}
    (hℓ : ∃ ℓ : Polynomial ℕ, ∀ κ w, dom κ w → w.length ≤ ℓ.eval κ)
    {Q R : Type} (Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R) :
    Computational.ProtocolCap authPartyPort authBack (fauth dom).toProtocol Sim C Z := by
  obtain ⟨ℓ, hlen⟩ := hℓ
  obtain ⟨c, d, -, -, (hcd : ∀ κ, ℓ.eval κ ≤ c * (κ + 1) ^ d)⟩ :=
    ControlTime.exists_le_gluePoly (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
  refine ⟨fun e => c * (e.secParam + 1) ^ d + 4, by realize_ppt,
    fun e _ oracle sO s0 hs0 => ?_⟩
  have h0 : s0 = { secParam := e.secParam } := (PMF.mem_support_pure_iff _ _).mp hs0
  refine RepliesFitOn.of_inv _ _ _ _ _ (fun s : AuthState =>
    s.secParam = e.secParam ∧ ∀ w, s.slot.msg = some w → dom e.secParam w = true)
    (fun q s x ⟨hsp, hdom⟩ hx => ?_) oracle _ s0
    ⟨congrArg AuthState.secParam h0, fun _ hw => by
      subst h0
      cases hw⟩ sO
  rcases q with ⟨i, inp⟩ | nq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨Nat.zero_le _, hsp, hdom⟩
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      obtain ⟨f1, -, -, f4⟩ := AuthState.input_facts dom i inp s
      have hrep : (authPartyPort.reply (AuthState.input dom i inp s).1).length ≤
          c * (e.secParam + 1) ^ d + 4 := by
        cases inp with
        | send _ => enc_len [AuthState.input, authPartyPort, WordPort.party]
        | recv =>
          simp only [AuthState.input, AuthSlot.read]
          split_ifs
          · cases hm : s.slot.msg with
            | none => enc_len [authPartyPort, WordPort.party]
            | some w =>
              have hw := (hlen e.secParam w (hdom w hm)).trans (hcd e.secParam)
              enc_len [authPartyPort, WordPort.party, authIn]
          · enc_len [authPartyPort, WordPort.party]
          · enc_len [authPartyPort, WordPort.party]
      exact ⟨hrep, f1.trans hsp, fun w hw => (f4 w hw).elim (hdom w) fun h => hsp ▸ h.2.2⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure
      (fauth_corruptRouter_handle_inr dom e.secParam C nq s ▸ hx)
    obtain ⟨f1, -, -, f4⟩ := authRouted_facts dom C nq s
    have hrep := length_authIdealNetPort_reply_authRouted_le dom C nq s fun w hw =>
      (hlen e.secParam w (hdom w hw)).trans (hcd e.secParam)
    exact ⟨hrep, f1.trans hsp, fun w hw => (f4 w hw).elim (hdom w) fun h => hsp ▸ h⟩

/-- For any polynomial-time decidable domain `dom` (no length bound), `(fauth dom).toProtocol`
satisfies `Computational.ProtocolCap` against every `AdversaryRequestCostBounded` adversary `Sim`
and `HasPolyRequestCost` environment `Z` (no `Sim.IsPPT` or `Z.IsPPT` required). -/
theorem protocolCap_fauth_of_cost {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R}
    (hSimCost : AdversaryRequestCostBounded authIdealNetPort control Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : HasPolyRequestCost authPartyPort control Z) :
    Computational.ProtocolCap authPartyPort authBack (fauth dom).toProtocol Sim C Z :=
  ((fauth_isPPT hdom).toProtocol.corruptRouter
    (WordPort.computable_partyIndex authIn)).replyCapOn_of_cost C (absorbAdversary C Sim Z)
    (hasPolyRequestCost_absorbAdversary authPartyPort authIdealNetPort control hSimCost C Z hZ)

/-- For any polynomial-time decidable domain `dom` (no length bound), every strict-PPT
`AdversaryRequestCostBounded` adversary `Sim` and `HasPolyRequestCost` environment `Z` carry full
ideal-side `Computational.ExecCap` against `(fauth dom).toProtocol` (`#10521`). -/
theorem execCap_fauth_of_cost {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R}
    (hSim : Sim.IsPPT authIdealNetPort control)
    (hSimCost : AdversaryRequestCostBounded authIdealNetPort control Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : HasPolyRequestCost authPartyPort control Z) :
    Computational.ExecCap authPartyPort authBack control (fauth dom).toProtocol Sim C Z :=
  ⟨(hSim.liftAdversary (party := authPartyPort)).replyCapOn_of_cost C Z hZ,
    protocolCap_fauth_of_cost hdom control hSimCost C Z hZ⟩

/-- For any polynomial-time decidable domain `dom`, strict-PPT `AdversaryRequestCostBounded`
adversary `Sim`, and strict-PPT `HasPolyRequestCost` environment `Z`, the output law
(`ProbComp.eval`) of untruncated `exec (fauth dom).toProtocol Sim C Z` is realized by one uniform
closed strict-PPT machine in `(1^κ, z)` (`#10521`; no length bound on `dom` required). -/
theorem isPPT_exec_fauth_of_cost {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool)
    {Q R : Type} (control : WordPort Q R)
    {Sim : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R}
    (hSim : Sim.IsPPT authIdealNetPort control)
    (hSimCost : AdversaryRequestCostBounded authIdealNetPort control Sim)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) Q R)
    (hZ : Z.IsPPT authPartyPort control)
    (hZCost : HasPolyRequestCost authPartyPort control Z) :
    IsPPT encBool (fun κ z => exec (fauth dom).toProtocol Sim C Z κ z) :=
  have hCap := execCap_fauth_of_cost hdom control hSim hSimCost C Z hZCost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex authIn) (fauth_isPPT hdom).toProtocol
    hSim hZ C hCap.1 hCap.2

end Cslib.Crypto.Protocols.UC
