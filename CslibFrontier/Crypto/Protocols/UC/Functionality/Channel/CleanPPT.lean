/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# State-cleaning strict-PPT wrapper for `fauth`

Wraps `fauth` as `fauthClean`, normalizing `AuthState` via `AuthState.clean` before each activation
so it satisfies the all-state `Machine.IsReplyBounded` premise of
`Environment.IsPPT.hetSessionHopEnv` (which `fauth` fails on unreachable states holding oversized
`AuthState.slot.msg`). Fixed two-party (`Fin 2`) static-corruption pull model; no ITM UC
equivalence [Canetti2020] is claimed.

## Main definitions and results

* `AuthState.clean`, `fauthClean`: state normalizer and cleaned `fauth` protocol wrapper.
* `isPPT_fauthClean`, `fauthClean_isReplyBounded`, `fauthClean_routed_step_empty`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §4 (context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Reset `s.secParam` to `κ` and clear `s.slot` unless its stored message satisfies `dom κ`. -/
@[expose] def AuthState.clean (dom : ℕ → List Bool → Bool) (κ : ℕ) (s : AuthState) : AuthState :=
  { secParam := κ, slot := if s.slot.msg.elim true (dom κ) then s.slot else {} }
/-- State-cleaning `Protocol` wrapper around `fauth dom`, agreeing with it on all clean states. -/
@[expose] def fauthClean (dom : ℕ → List Bool → Bool) :
    Protocol 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) := fun κ _ =>
  { State := AuthState, init := pure { secParam := κ }
    handle
      | .inl (i, x) => fun s => pure (AuthState.input dom i x (s.clean dom κ))
      | .inr b => fun s => pure (AuthState.backdoor b (s.clean dom κ)) }
private theorem cleanAuth_step (dom : ℕ → List Bool → Bool) (κ : ℕ) (s : AuthState) :
    (∀ w, (s.clean dom κ).slot.msg = some w → dom κ w = true) ∧
      (∀ i x, (AuthState.input dom i x (s.clean dom κ)).2.clean dom κ =
        (AuthState.input dom i x (s.clean dom κ)).2) ∧
      (∀ b, (AuthState.backdoor b (s.clean dom κ)).2.clean dom κ =
        (AuthState.backdoor b (s.clean dom κ)).2) := by
  have hok : ∀ w, (s.clean dom κ).slot.msg = some w → dom κ w = true := fun w hw => by
    by_cases hall : s.slot.msg.elim true (dom κ) = true
    · simp only [AuthState.clean, hall, ↓reduceIte] at hw
      simpa [hw] using hall
    · simp [AuthState.clean, hall] at hw
  have hfix : ∀ t : AuthState, t.secParam = κ → (∀ w, t.slot.msg = some w → dom κ w = true) →
      t.clean dom κ = t := fun ⟨κ', sl⟩ hκ ht => by
    subst hκ
    cases hm : sl.msg <;> simp [AuthState.clean, hm, fun h => ht _ h]
  refine ⟨hok, fun i x => ?_, fun b => ?_⟩
  · obtain ⟨hκ, -, -, hnew⟩ := AuthState.input_facts dom i x (s.clean dom κ)
    exact hfix _ hκ fun w hw => (hnew w hw).elim (hok w) fun ⟨_, _, hv⟩ => hv
  · cases b
    · exact hfix _ rfl hok
    · exact hfix _ rfl fun w hw => hok w (by simpa [AuthState.backdoor, AuthSlot.release_msg]
        using hw)

private theorem cleanAuth_opt_len {dom : ℕ → List Bool → Bool} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, dom κ w = true → w.length ≤ ℓ.eval κ) (κ : ℕ) (s : AuthState) :
    (encSilentOption encBits (s.clean dom κ).slot.msg).length ≤ ℓ.eval κ + 1 := by
  cases hm : (s.clean dom κ).slot.msg with
  | none => exact Nat.zero_le _
  | some w => exact Nat.add_le_add_right (hℓ κ w ((cleanAuth_step dom κ s).1 w hm)) 1

private theorem length_encAuthState_clean_le (dom : ℕ → List Bool → Bool) (κ : ℕ) (s : AuthState) :
    (encAuthState (s.clean dom κ)).length ≤ (encAuthState s).length + 2 * κ := by
  rw [length_encAuthState, length_encAuthState]
  dsimp only [AuthState.clean]
  split_ifs
  · omega
  · change 2 * κ + 2 * 0 + 3 ≤ _
    omega

/-- `fauthClean dom` is uniform strict PPT for polytime `dom`. -/
theorem isPPT_fauthClean {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    (fauthClean dom).IsPPT authPartyPort authBack := by
  let d := authStateDecoder
  let iE := WordInterface.protocol authPartyPort authBack
  let ePS := encProd (encPPTParam 2) encAuthState
  have _ : ComputableInPolyTime (fun x : ℕ × AuthState => x.2.clean dom x.1)
      (encProd encUnary encAuthState) encAuthState := by realize_ppt [AuthState.clean]
  have _ := computable_authState_input hdom
  have _ := computable_authState_backdoor
  have hp : ComputableInPolyTime (fun ⟨⟨p, s⟩, q⟩ => AuthState.input dom q.1 q.2
      (s.clean dom p.secParam)) (encProd ePS authPartyPort.query)
      (encProd authPartyPort.reply encAuthState) := by realize_ppt
  have hn : ComputableInPolyTime (fun ⟨⟨p, s⟩, b⟩ => AuthState.backdoor b
      (s.clean dom p.secParam)) (encProd ePS authBack.query)
      (encProd authBack.reply encAuthState) := by realize_ppt
  exact ⟨{
    codec := fun _ _ => .ofDecoder d, normalize := WordCodec.computable_normalize_ofDecoder d
    init := (isPPTOn_iff_encoded.mp (by realize_ppt : ComputableInPolyTime
      (fun p : PPTParam 2 => ({ secParam := p.secParam } : AuthState))
      (encPPTParam 2) encAuthState).isPPTOn).congr fun _ => rfl
    handle := IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
      (tag := fun ⟨_, ⟨c, _⟩, _⟩ => c)
      (branch := fun c ⟨p, ⟨_, w⟩, sw⟩ => wordHandle (fauthClean dom) WordInterface.empty iE
        (fun _ _ => WordCodec.ofDecoder d) p (c, w) sw)
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))) fun
      | .inl () => (PPTCertificate.ofDecoder_branch d authPartyPort
          (WordInterface.empty.isOraclePPTOn_lowerWith_pure
            (lim := fun ⟨⟨p, _⟩, _⟩ => p.replyBound) hp)).congr fun _ _ _ _ => rfl
      | .inr () => (PPTCertificate.ofDecoder_branch d authBack
          (WordInterface.empty.isOraclePPTOn_lowerWith_pure
            (lim := fun ⟨⟨p, _⟩, _⟩ => p.replyBound) hn)).congr fun _ _ _ _ => rfl
    growth := fun p w =>
      2 * p.secParam + 2 * ((authPartyPort.query (authPartyPort.queryDecoder.decode w)).length + 1)
    growth_poly := by
      have hq : PolyBounded (fun w : List Bool => (encBits w).length)
          (fun w => (authPartyPort.query (authPartyPort.queryDecoder.decode w)).length) :=
        authPartyPort.queryDecoder.computableInPolyTime.polyBounded_length
      growth_poly [hq]
    preserve := fun p req s _ hres => by
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      rcases req with ⟨⟨⟩ | ⟨⟩, w⟩ <;> obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      · change (encAuthState (AuthState.input dom (authPartyPort.queryDecoder.decode w).1
          (authPartyPort.queryDecoder.decode w).2 ((d.decode (encAuthState s)).clean dom
            p.secParam)).2).length ≤ (encAuthState s).length + _
        rw [d.decode_enc s]
        refine (length_encAuthState_input_le dom _ _ _).trans
          ((Nat.add_le_add_right (length_encAuthState_clean_le dom p.secParam s) _).trans ?_)
        cases hq : (authPartyPort.queryDecoder.decode w).2 with
        | recv => exact Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Nat.zero_le _) _
        | send m =>
          have hlen : m.length + 2 ≤
              (authPartyPort.query (authPartyPort.queryDecoder.decode w)).length := by
            change m.length + 2 ≤ (encProd (encFinEnum (Fin 2)) authIn.query _).length
            enc_len [hq, show (authIn.query (.send m)).length = m.length + 1 from rfl]
          dsimp only
          omega
      · change (encAuthState (AuthState.backdoor _ ((d.decode (encAuthState s)).clean dom
          p.secParam)).2).length ≤ (encAuthState s).length + _
        rw [d.decode_enc s, length_encAuthState_backdoor]
        exact (length_encAuthState_clean_le dom p.secParam s).trans (by omega) }⟩

/-- Every reply of `fauthClean dom` from any state is bounded by `ℓ.eval κ + 1` bits. -/
theorem fauthClean_isReplyBounded {dom : ℕ → List Bool → Bool} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, dom κ w = true → w.length ≤ ℓ.eval κ) :
    Machine.IsReplyBounded (fauthClean dom) WordInterface.empty
      (WordInterface.protocol authPartyPort authBack) := by
  refine ⟨fun p => ℓ.eval p.secParam + 1,
    .add (.of_polynomiallyBounded_comp (.polynomial_eval ℓ) (by growth_poly)) (.const 1), ?_⟩
  rintro p (⟨_, _ | _⟩ | (_ | _)) s y hy
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.zero_le _
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    dsimp only [WordInterface.protocol, AuthState.input, AuthSlot.read]
    split_ifs <;> first | exact Nat.zero_le _ | exact cleanAuth_opt_len hℓ p.secParam s
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ cleanAuth_opt_len hℓ p.secParam s
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.zero_le _

/-- At `C = ∅`, routed `fauthClean dom` and `fauth dom` agree on clean states and stay clean. -/
theorem fauthClean_routed_step_empty (dom : ℕ → List Bool → Bool) (κ : ℕ)
    (e : (Fin 2 × AuthInput) ⊕ RoutedNetQ 2 AuthInput AuthBackdoor) {s : AuthState}
    (hcl : s.clean dom κ = s) :
    ∃ (rep : protocolSpec 2 AuthInput (List Bool) (RoutedNetQ 2 AuthInput AuthBackdoor)
        (RoutedNetR (List Bool) (Option (List Bool))) e) (s' : AuthState),
      ((corruptRouter ∅ ((fauth dom).toProtocol κ ∅)).handle e).run s = pure (rep, s') ∧
      ((corruptRouter ∅ (fauthClean dom κ ∅)).handle e).run s = pure (rep, s') ∧
      s'.clean dom κ = s' := by
  obtain ⟨-, hin, hbk⟩ := cleanAuth_step dom κ s
  let c1 := (fauth dom).toProtocol κ ∅
  let c2 := fauthClean dom κ ∅
  have h0 := @Finset.notMem_empty (Fin 2)
  rcases e with ⟨i, x⟩ | ⟨i, x⟩ | b
  · exact ⟨(AuthState.input dom i x s).1, (AuthState.input dom i x s).2,
      congrArg (·.run s) (corruptRouter_handle_inl_of_notMem ∅ c1 (h0 i) x),
      (congrArg (·.run s) (corruptRouter_handle_inl_of_notMem ∅ c2 (h0 i) x)).trans
        (congrArg (fun t => pure (AuthState.input dom i x t)) hcl),
      by simpa only [hcl] using hin i x⟩
  · exact ⟨.inl none, s, congrArg (·.run s) (corruptRouter_handle_inr_inl_of_notMem ∅ c1 (h0 i) x),
      congrArg (·.run s) (corruptRouter_handle_inr_inl_of_notMem ∅ c2 (h0 i) x), hcl⟩
  · exact ⟨.inr (AuthState.backdoor b s).1, (AuthState.backdoor b s).2, rfl,
      congrArg (fun t : AuthState => (pure ((.inr (AuthState.backdoor b t).1 :
        RoutedNetR (List Bool) (Option (List Bool))), (AuthState.backdoor b t).2) :
        ProbOracleComp OracleSpec.empty _)) hcl, by simpa only [hcl] using hbk b⟩

end Cslib.Crypto.Protocols.UC
