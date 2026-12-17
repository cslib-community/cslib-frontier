/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Security

/-!
# Computational UC emulation for the authenticated channel over signatures

Pairs the zero-error execution equivalence (`eval_exec_authChannel_eq` and `authChannel_close` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Security.lean`) with the uniform
strict-PPT simulator certificates in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Certificates.lean` to derive
`Computational.EmulatesOn` (`authChannel_emulatesOn`) and the direct dummy-adversary witness
(`authChannelDummyWitness`) for `compose (authChannelProtocol D) fsig.toProtocol` realizing
`(fauth D.msg).toProtocol` across all four static corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}`
(#1212, #5293, #8377).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based uniform strict-PPT
word model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and `PPT.lean`), over ideal
`fsig` and embedded key-registration `fauth D.key` (no equivalence to interactive Turing machine UC
[Canetti2020] or [Canetti2004] is claimed):

* `authChannelSource control` uses `authChannelRealNetPort`, imposes `SteadyAdversaryAdmissible`
  on general adversaries `A`, and imposes no extra restriction (`tester := True`) on strict-PPT
  environments `Z` (nor on `authChannelTarget`, which is `Computational.Profile.all
  authIdealNetPort`).
* Against `dummyAdversary 2 AuthChanRealQ AuthChanRealR`, `authChannelSource_eligible_dummy` and
  `authChannelDummyWitness` cover every strict-PPT environment `Z` and strict-PPT auxiliary-input
  sampler unconditionally across all four static corruption sets (`∅`, `{0}`, `{1}`, `{0, 1}`),
  backed directly by `authChannelSim D` without hardness assumptions. Removing the
  `SteadyAdversaryAdmissible` condition for general adversaries is tracked in #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authChannelSource`, `Cslib.Crypto.Protocols.UC.authChannelTarget`:
  real- and ideal-world `Computational.Profile`s for `authChannelProtocol D` over `fsig` and
  `(fauth D.msg).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.authChannelSource_eligible_dummy`: `dummyAdversary` is unconditionally
  eligible under `authChannelSource`.
* `Cslib.Crypto.Protocols.UC.authChannelWitness`: designated `Computational.Witness` pairing any
  `authChannelSource`-eligible adversary `A` with `compSim (authChannelSim D) A`.
* `Cslib.Crypto.Protocols.UC.authChannel_emulatesOn`: uniform strict-PPT `Computational.EmulatesOn`
  realizing `(fauth D.msg).toProtocol` from `compose (authChannelProtocol D) fsig.toProtocol` across
  all static corruption sets.
* `Cslib.Crypto.Protocols.UC.authChannelDummyWitness`: designated `Computational.Witness` pairing
  `dummyAdversary` directly with `authChannelSim D`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision; section locator not
  verified): authentication from signatures and registered keys.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Library construction (no cited definition): real-world computational UC profile for
`compose (authChannelProtocol D) fsig.toProtocol` over control port `control` (#1212, #5293,
#8377). Uses `authChannelRealNetPort`, requires `SteadyAdversaryAdmissible` on adversaries `A`, and
imposes no extra tester condition beyond strict PPT of `Z`. -/
@[expose] def authChannelSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R where
  network := authChannelRealNetPort
  adversary A := SteadyAdversaryAdmissible authChannelRealNetPort control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fauth D.msg).toProtocol` at `authIdealNetPort`, imposing no extra predicates beyond strict PPT
(#1212, #5293, #8377). -/
@[expose] def authChannelTarget (Q R : Type) :
    Computational.Profile 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) Q R :=
  Computational.Profile.all authIdealNetPort

/-- `dummyAdversary` is unconditionally eligible under `authChannelSource`. -/
theorem authChannelSource_eligible_dummy :
    (authChannelSource authChannelRealNetPort).Eligible authChannelRealNetPort
      (dummyAdversary 2 AuthChanRealQ AuthChanRealR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 authChannelRealNetPort,
    steadyAdversaryAdmissible_dummy 2 authChannelRealNetPort⟩

/-- Library construction (not the cited theorem, which is stated in another model): designated
uniform strict-PPT `Computational.Witness` showing `compSim (authChannelSim D) A` simulates any
`authChannelSource`-eligible adversary `A` over any control port `control` under
`AuthChanDomains.Efficient D` (#1212, #5293, #8377; pull-based model with ideal `fsig` and
embedded `fauth D.key`, not ITM UC [Canetti2020]; zero distinguishing error across all static
corruption sets `C ⊆ Fin 2` and all strict-PPT environments). -/
theorem authChannelWitness (D : AuthChanDomains) (hD : D.Efficient) {Q R : Type}
    (control : WordPort Q R)
    (A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R)
    (hA : (authChannelSource control).Eligible control A) :
    Computational.Witness authPartyPort control (authChannelSource control)
      (authChannelTarget Q R) (compose (authChannelProtocol D) fsig.toProtocol)
      (fauth D.msg).toProtocol A (compSim (authChannelSim D) A) where
  eligible := ⟨isPPT_compSim_authChannelSim D hD hA.2, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := authChannel_close D A C Z

/-- Library construction (not the cited theorem, which is stated in another model): under
`AuthChanDomains.Efficient D`, `compose (authChannelProtocol D) fsig.toProtocol` computationally
emulates `(fauth D.msg).toProtocol` in the sense of `Computational.EmulatesOn` from
`authChannelSource control` to `authChannelTarget Q R`, across all four static corruption sets
`∅, {0}, {1}, {0, 1}` (#1212, #5293, #8377). Pull-based model over ideal `fsig` and embedded
`fauth D.key` (not ITM UC [Canetti2020]); `authChannelSource` restricts general adversaries to
`SteadyAdversaryAdmissible` (while `authChannelDummyWitness` covers `dummyAdversary` and all
strict-PPT environments unconditionally). -/
theorem authChannel_emulatesOn (D : AuthChanDomains) (hD : D.Efficient) {Q R : Type}
    (control : WordPort Q R) :
    Computational.EmulatesOn authPartyPort control (authChannelSource control)
      (authChannelTarget Q R) (compose (authChannelProtocol D) fsig.toProtocol)
      (fauth D.msg).toProtocol :=
  fun A hA => ⟨compSim (authChannelSim D) A, authChannelWitness D hD control A hA⟩

/-- Library construction (not the cited theorem, which is stated in another model): under
`AuthChanDomains.Efficient D`, `authChannelSim D` itself is a direct `Computational.Witness`
against `dummyAdversary` at `authChannelRealNetPort` for every strict-PPT environment `Z` and
sampler `draw` across all four static corruption sets `∅, {0}, {1}, {0, 1}` (#1212, #5293,
#8377; not ITM UC [Canetti2020]). -/
theorem authChannelDummyWitness (D : AuthChanDomains) (hD : D.Efficient) :
    Computational.Witness authPartyPort authChannelRealNetPort
      (authChannelSource authChannelRealNetPort)
      (authChannelTarget AuthChanRealQ AuthChanRealR)
      (compose (authChannelProtocol D) fsig.toProtocol) (fauth D.msg).toProtocol
      (dummyAdversary 2 AuthChanRealQ AuthChanRealR) (authChannelSim D) where
  eligible := ⟨isPPT_authChannelSim D hD, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := Computational.Close.of_eval_eq fun κ z => eval_exec_authChannel_eq D C Z κ z

end Cslib.Crypto.Protocols.UC
