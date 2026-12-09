/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encChildView` (`ChildView`) in
-- `Computability.Circuit.Frontier.TensorNetwork.ChildNumbering`.
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ChildNumbering

/-!
# Encoding Layout Tests for `TensorNetwork.ChildNumbering`

Checked `rfl` equality verifying the purely private flat right-nested `enc_structure` layout of
`encChildView` (`ChildView`) in
`CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ChildNumbering`.
-/

namespace Cslib.Circuits.Frontier.ChildNumbering

open Turing.MultiTapeTM

example (x : ChildView) :
    encChildView x =
      encProd (encList encNat)
        (encProd encNat (encProd (encList (encProd encNat encNat)) (encList encNat)))
        (x.groups, x.group, x.edges, x.packets) := rfl

end Cslib.Circuits.Frontier.ChildNumbering
