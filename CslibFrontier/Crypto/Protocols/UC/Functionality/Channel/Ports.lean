/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Certified binary word ports for the ideal authenticated channel (`fauth`)

Total, polynomial-time-decodable `WordPort` presentations for the party and backdoor interfaces of
`Cslib.Crypto.Protocols.UC.fauth` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`)
in this library's static-corruption, two-party, pull-based word model (#8377, #5293; no
equivalence with polynomial-time ITM UC [Canetti2020] is claimed).

Shared by `CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/PPT.lean` and downstream
constructions such as `CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Ports.lean`
and `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Ports.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthInput.equivOption`,
  `Cslib.Crypto.Protocols.UC.AuthBackdoor.equivBool`: bijective payload equivalences for
  `AuthInput` and `AuthBackdoor`.
* `Cslib.Crypto.Protocols.UC.authIn`, `Cslib.Crypto.Protocols.UC.authPartyPort`,
  `Cslib.Crypto.Protocols.UC.authBack`, `Cslib.Crypto.Protocols.UC.authIdealNetPort`: per-party,
  two-party, backdoor, and statically routed network word ports for `fauth`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Equivalence between `AuthInput` (two-party, pull-based `fauth` party inputs) and
`Option (List Bool)`, mapping `recv` to `none` and `send w` to `some w`. -/
port_equiv AuthInput.equivOption : AuthInput ≃ Option (List Bool) where
  | .recv <=> none
  | .send w <=> some w

/-- Equivalence between `AuthBackdoor` (pull-based `fauth` backdoor queries) and `Bool`, mapping
`leak` to `false` and `release` to `true`. -/
port_equiv AuthBackdoor.equivBool : AuthBackdoor ≃ Bool where
  | .leak <=> false
  | .release <=> true

/-- Word port for `fauth` per-party inputs and word outputs. -/
def authIn : WordPort AuthInput (List Bool) :=
  .ofDecoder ((Decoder.option .bits).mapEquiv AuthInput.equivOption) .bits

/-- Two-party word port for `fauth` party inputs and outputs. -/
abbrev authPartyPort : WordPort (Fin 2 × AuthInput) (Option (List Bool)) :=
  WordPort.party authIn

/-- Word port for pull-based `fauth` backdoor queries and optional word replies. -/
def authBack : WordPort AuthBackdoor (Option (List Bool)) :=
  .ofDecoder (Decoder.bool.mapEquiv AuthBackdoor.equivBool) (.option .bits)

/-- Statically routed network word port of `fauth`: a `false` tag bit followed by a party query
(`authPartyPort`), or a `true` tag bit followed by a backdoor query (`authBack`). -/
def authIdealNetPort :
    WordPort (RoutedNetQ 2 AuthInput AuthBackdoor) (RoutedNetR (List Bool) (Option (List Bool))) :=
  WordPort.sum authPartyPort authBack

end Cslib.Crypto.Protocols.UC

end
