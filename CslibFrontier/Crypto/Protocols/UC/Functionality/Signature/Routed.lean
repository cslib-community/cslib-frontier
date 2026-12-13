/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Static-corruption routed step laws for `fsig`

Provides the pure static-corruption routed transition functions `sigRoutedCall` and
`sigRoutedNet` for the ideal signature functionality `fsig`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`), together with the deterministic
`corruptRouter` single-step equations `fsig_router_party` and `fsig_router_net`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigRoutedCall`, `Cslib.Crypto.Protocols.UC.sigRoutedNet`:
  static-corruption routed transitions of `fsig`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigRoutedNet_inl`, `Cslib.Crypto.Protocols.UC.sigRoutedNet_inr`:
  case splits of `sigRoutedNet`.
* `Cslib.Crypto.Protocols.UC.fsig_router_party`, `Cslib.Crypto.Protocols.UC.fsig_router_net`:
  single-step routing equations for `fsig` behind `corruptRouter`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- One party activation of `fsig` behind `corruptRouter`, as a function of the state. -/
def sigRoutedCall (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput) (e : SigState) :
    Option SigOutput × SigState :=
  if i ∈ C then (none, e) else fsigOnInput i x e

/-- One network activation of `fsig` behind `corruptRouter`, as a function of the state. -/
def sigRoutedNet (C : Finset (Fin 2)) (q : RoutedNetQ 2 SigInput SigBackQ) (e : SigState) :
    RoutedNetR SigOutput SigBackR × SigState :=
  routedPure C fsigOnInput fsigOnBackdoor q e

/-- A routed party query of `sigRoutedNet` runs `fsigOnInput` only for corrupted parties. -/
theorem sigRoutedNet_inl (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput) (e : SigState) :
    sigRoutedNet C (.inl (i, x)) e =
      if i ∈ C then (.inl (fsigOnInput i x e).1, (fsigOnInput i x e).2)
      else (.inl none, e) :=
  routedPure_inl C fsigOnInput fsigOnBackdoor i x e

/-- A backdoor query of `sigRoutedNet` runs `fsigOnBackdoor`. -/
theorem sigRoutedNet_inr (C : Finset (Fin 2)) (b : SigBackQ) (e : SigState) :
    sigRoutedNet C (.inr b) e = (.inr (fsigOnBackdoor b e).1, (fsigOnBackdoor b e).2) :=
  routedPure_inr C fsigOnInput fsigOnBackdoor b e

/-- Library infrastructure (no cited result): a party activation of `fsig` behind `corruptRouter`
runs `sigRoutedCall`. -/
theorem fsig_router_party (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput)
    (e : SigState) :
    ((corruptRouter C (fsig.toProtocol κ C)).handle (.inl (i, x))).run e =
      pure (sigRoutedCall C i x e) :=
  fsig.corruptRouter_handle_inl_run_pure κ C (fun _ _ _ => rfl) i x e

/-- Library infrastructure (no cited result): a network activation of `fsig` behind `corruptRouter`
runs `sigRoutedNet`. -/
theorem fsig_router_net (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigBackQ) (e : SigState) :
    ((corruptRouter C (fsig.toProtocol κ C)).handle (.inr q)).run e =
      pure (sigRoutedNet C q e) :=
  fsig.corruptRouter_handle_inr_run_pure κ C (fun _ _ _ => rfl) (fun _ _ => rfl) q e

end Cslib.Crypto.Protocols.UC

end
