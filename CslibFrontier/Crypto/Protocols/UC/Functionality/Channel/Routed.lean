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
* `Cslib.Crypto.Protocols.UC.authRouted_facts`: single routed-step invariants of `fauth`.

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

/-- Single routed-step invariants for `fauth dom`: `secParam` is preserved, an already recorded
word is preserved, `slot.msg` changes only when party `0` is corrupted (`0 ∈ C`), and any newly
recorded word lies in `dom r.secParam`. -/
theorem authRouted_facts (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (r : AuthState) :
    (authRouted dom C q r).2.secParam = r.secParam ∧
      (∀ w, r.slot.msg = some w → (authRouted dom C q r).2.slot.msg = some w) ∧
      ((0 : Fin 2) ∉ C → (authRouted dom C q r).2.slot.msg = r.slot.msg) ∧
      ∀ w, (authRouted dom C q r).2.slot.msg = some w →
        r.slot.msg = some w ∨ dom r.secParam w = true := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · have hstep : (authRouted dom C (.inl (i, x)) r).2 = (AuthState.input dom i x r).2 :=
        congrArg Prod.snd
          (routedPure_inl_of_mem (AuthState.input dom) AuthState.backdoor hi x r)
      rw [hstep]
      obtain ⟨f1, f2, f3, f4⟩ := AuthState.input_facts dom i x r
      exact ⟨f1, f2, fun h0 => f3 fun h => h0 (h ▸ hi),
        fun w h => (f4 w h).imp_right fun h' => h'.2.2⟩
    · have hstep : (authRouted dom C (.inl (i, x)) r).2 = r :=
        congrArg Prod.snd
          (routedPure_inl_of_notMem (AuthState.input dom) AuthState.backdoor hi x r)
      rw [hstep]
      exact ⟨rfl, fun _ h => h, fun _ => rfl, fun _ h => .inl h⟩
  · cases q with
    | leak => exact ⟨rfl, fun _ h => h, fun _ => rfl, fun _ h => .inl h⟩
    | release =>
      have hstep : (authRouted dom C (.inr .release) r).2 =
          { r with slot := r.slot.release } :=
        rfl
      rw [hstep]
      exact ⟨rfl, fun w h => (AuthSlot.release_msg r.slot).trans h,
        fun _ => AuthSlot.release_msg r.slot,
        fun w h => .inl ((AuthSlot.release_msg r.slot).symm.trans h)⟩

end Cslib.Crypto.Protocols.UC

end
