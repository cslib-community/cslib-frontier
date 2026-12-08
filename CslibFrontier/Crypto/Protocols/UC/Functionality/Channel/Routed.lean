/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Static-corruption routed step laws for `fauth`

Provides the pure static-corruption routed transition `authRouted` of the ideal authenticated
channel `fauth` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`), together with the
single-step unfolding lemmas `fauth_routedStep_run` and `fauth_corruptRouter_handle_inr` shared by
channel-embedding protocols and simulators.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authRouted`: static-corruption routing of `fauth` via `routedPure`.

## Main results

* `Cslib.Crypto.Protocols.UC.fauth_routedStep_run`: `(fauth dom).routedStep C q` evaluates to
  `authRouted dom C q`.
* `Cslib.Crypto.Protocols.UC.fauth_corruptRouter_handle_inr`: network activation of
  `corruptRouter C ((fauth dom).toProtocol κ C)` evaluates to `authRouted dom C q`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: authenticated communication.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- The routed step of `fauth dom` as a function of the state. -/
abbrev authRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 AuthInput AuthBackdoor → AuthState →
      RoutedNetR (List Bool) (Option (List Bool)) × AuthState :=
  routedPure C (AuthState.input dom) AuthState.backdoor

/-- Library infrastructure (no cited result): the routed step of `fauth` returns `authRouted`. -/
theorem fauth_routedStep_run (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (s : AuthState) :
    ((fauth dom).routedStep C q).run s = pure (authRouted dom C q s) :=
  (fauth dom).routedStep_run_pure C (onIn := AuthState.input dom) (onBack := AuthState.backdoor)
    (fun _ _ _ => rfl) (fun _ _ => rfl) q s

/-- Library infrastructure (no cited result): a network activation of `fauth` behind `corruptRouter`
returns `authRouted`. -/
theorem fauth_corruptRouter_handle_inr (dom : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (s : AuthState) :
    ((corruptRouter C ((fauth dom).toProtocol κ C)).handle (.inr q)).run s =
      pure (authRouted dom C q s) :=
  (fauth dom).corruptRouter_handle_inr_run_pure κ C (onIn := AuthState.input dom)
    (onBack := AuthState.backdoor) (fun _ _ _ => rfl) (fun _ _ => rfl) q s

end Cslib.Crypto.Protocols.UC

end
